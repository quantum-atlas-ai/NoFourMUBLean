import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_2.v).add v.v) T1_9 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1007891003171588858, 8038749839690074, 863793467411761538, 0, 1142796578774804594, 1388568833629124674, 2927674005524674178, 0, 0, 0, 420316905336431810, 0, 654407328717342962, 537621601476381466, 6864919556753690, 1686268203851368642, 862777975825368650, 0, 340043759733857798, 727968366752440190, 7207777979079490, 7629698142518774, 1686822357253872450, 782161782890273034, 0, 0, 7339333138221362, 7876736273614434, 21, 21, 8959127894690966] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add v.v) T1_9 T2_2 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix31 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([8540658791319482, 1714423826422630634, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix34 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([1489217929221711626, 2415938925280896986, 3233681285271316714] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix37 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([2289477874470331658, 2738197117853583026, 0, 2323865909302847866, 2341880436325452674, 2891318624765979162, 2792407687712024594, 2900722776721615306, 0, 2486321242157772630, 3404728552030366846, 4004770365999320830] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_4.v).add v.v) T1_9 T2_2 T3_1 T4_4 v

theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix49 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_0 ([0, 2191891351548665854, 0, 1309229548345221118, 836298991218307070, 1079696041358651390, 3524502923110510590, 0, 2858070531283233830, 2606150427605322322, 13, 13, 3200528820405242858, 2858598297065916786, 3465836578519091450, 3299414498891139042, 2893738687704231718, 2497817745390333182, 3388958725387590314, 13, 3380224280836804518, 2849300825848319190, 3645699088104733322, 3380268185540376914, 2543862881218628782, 4511112886680882518, 0, 3273294500191528970, 3709127715084949626, 3502217219393193722, 3389214841388084430, 3466619446371454054, 3997041431095450202, 3664100514778527930, 4060575611078801378, 1309396835749752830, 0, 2380328553446920190, 3217804347294415714, 3037450478610575030, 2776707175902261246, 3942523246275501238, 3510564710853655370, 3690260231720902102, 0, 2992854390067170574, 3951970250139433778, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix98 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_1 ([3210358453538819902] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix99 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_1_4_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_10.l suffix101 = some suffix102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_10.l ([923752492355323638] ++ tail) = some tail from by
      intro tail
      rfl) suffix102
  | decide +kernel

theorem ok_root_1_4_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_10.r suffix102 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_10.r ([0, 1032450212093054054, 978534559862828382, 537604009315535586, 483657570759736322, 1666481392866651374, 1612482177643679374, 540440628924504014, 0, 816572098961001902, 807608880154500614, 335, 335, 335, 335, 335, 335, 951671291605233014, 899, 723, 723, 335, 335, 335, 335, 978345443384905470, 960375025332055878, 723, 723, 17, 1657808023665217534, 723, 335, 1104446232859037390, 1095474217967906582, 723, 723, 1747704274547953662, 1747844917588897790, 723, 723, 13, 1352368513029942414, 978983160816953834, 934043921490742018, 2035978872157014978, 2018017250025090350, 1468868367152743934, 0, 1077763285003119934, 899, 807987112389368754, 899, 1576893184961171102, 899, 335, 335, 13, 899, 943086305050381154, 899, 1712036358078909998, 899, 1928464227499894010, 899, 1235033029774495398, 899, 951724068029287750, 899, 1846748367717994494, 899, 1441864360885104294, 723, 13, 899, 13, 899, 1954782076546674686, 899, 1604020335648886334, 899, 591356933162012046, 1225304550854848214, 1059757682335394998, 1747933213459819870] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_1_4_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_10.l suffix187 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_10.l ([546584820904559858] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_1_4_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_10.r suffix188 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_10.r ([0, 51751811695200546, 6803750539721282, 21, 0, 723, 335, 723, 723, 335, 335, 0, 335, 335, 723, 335, 335, 335, 335, 335, 723, 335, 723, 723, 335, 335, 335, 335, 723, 723, 723, 335, 335, 723, 335, 723, 723, 723, 723, 723, 335, 723, 335, 7041142555723066, 0, 723, 335, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 547174158733445106, 493210127983225106, 142316385678403090, 70346752536889098, 582107841775297350, 0, 723, 723, 723, 723, 335, 335, 335, 335, 682334923919358354, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 547578779558109966, 0, 723, 723, 723, 723, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 15423946917981238, 5250367356844642, 0, 723, 546866294789917498, 51945325322381714, 1149759306374130026, 0, 723, 723, 723, 723, 723, 723, 13, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_1_4_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_10.l suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_10.l ([2458973700924999330] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_1_4_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_10.r suffix349 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_10.r ([0, 17, 2819260789681581182, 2476987652237953410, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 17, 2765217670694973270, 335, 335, 335, 335, 335, 4093777637619243298, 17, 3062455435457563610, 2882312030540171210, 0, 335, 335, 335, 335, 335, 335, 335, 335, 2864297218945838566, 899, 2369016546551448434, 335, 3868598540036299746, 3913634433138539614, 335, 335, 17, 2837275341899722558, 2729189135602003550, 335, 17, 335, 335, 2918340221041471134, 899, 2846282811653647886, 899, 3715476247001906518, 3976684827863129058, 4012713513129090142, 17, 4463073072894662570, 2684152749090491590, 3008412222380526614, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_1_4_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_10.l suffix420 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_10.l ([1613097905725219214] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_1_4_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_10.r suffix421 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_10.r ([0, 1513288638110380846, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 3879552079164862606, 2378736229860692078, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 723, 723, 335, 4490121135609870698, 335, 335, 335, 1848906960496746502, 0, 335, 335, 335, 335, 335, 335, 723, 335, 723, 723, 335, 335, 335, 723, 335, 723, 335, 335, 723, 723, 723, 723, 723, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 0, 723, 723, 723, 723, 335, 335, 76675068477831266, 0, 723, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 723, 335, 723, 723, 723, 723, 723, 4220168972550535114, 3950915849967104982] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_1_4_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_10.l suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_10.l ([2333920135290946898] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_1_4_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_10.r suffix596 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_10.r ([0, 13, 13, 1343906671710374386, 13, 2342461140939598818, 1973812484982613970, 0, 13, 899, 13, 899, 1838181128060087726, 899, 2365608060269462594, 899, 13, 899, 13, 899, 13, 899, 13, 899, 13, 899, 13, 899, 13, 899, 1748170708012985798, 899, 13, 899, 899, 13, 899, 13, 13, 2307263575042598842, 13, 2171456296067443718, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_1_4_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_10.l suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_10.l ([1713351375089754590] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_1_4_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_10.r suffix640 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_10.r ([0, 13, 970626872605034442, 610822688051684730, 1569262575317533810, 0, 13, 899, 583721925458343690, 574723522262964114, 1947081158410748594, 899, 1452059033613811934, 723, 13, 899, 13, 727881093948897002, 1353195346277467970, 899, 1034213829666513814, 2155117554289889522, 13, 899, 700375710582221138, 723, 1406534853642988354, 899, 723, 723, 13, 13, 13, 13, 13, 899, 1227129740974253970, 1920578529639908046, 1164668685237649694, 0, 358964156999382282, 723, 723, 723, 723, 723, 723, 521146520151258162, 512165709158692002, 1, 1, 683755494204813366, 1, 723, 723, 723, 723, 723, 723, 723, 13, 628749125454534498, 430960178184893826, 908042671188313194, 723, 723, 13, 1106280219512382438, 1983716886161859302, 2010800056392508414, 1, 1687306109659627526, 1042288641752697386, 610426863169759306, 1658798005318510594, 1429118822017836594, 565043420339094462, 2118288312138631138, 1704678426706773146] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_1_4_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_10.l suffix719 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_10.l ([2936707594102498286] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_1_4_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_10.r suffix720 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_10.r ([0, 3170542285992167874, 3305650119917603594, 3323665308919616906, 0, 2954369305865112966, 899, 2972384168214432602, 899, 3940656211274636178, 3985692104368495638, 4598198859422759066, 4607267450856135010, 3026427028668189982, 899, 3134513986577058378, 899, 4039735385704053690, 4607346933588023202, 4607390742162151562, 2990397879394881142, 899, 2963376496303607222, 899, 3760512311886077238, 4066756897577409434, 4102785582843370518, 3044449922388168374, 3053483767620136238, 899, 4156846464938130362, 4607399779184408066, 3414265075663315918, 3823846350495225130, 4607646559255835714, 3305729241319004954, 3360159542249744802] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_1_4_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_10.l suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_10.l ([2487609579184857094] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_1_4_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_10.r suffix758 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_10.r ([0, 2811736759085236230, 0, 2640173705869239286, 899, 2092435540260536326, 723, 4536260724657222406, 335, 3699840308976324614, 335, 2820594767919415886, 899, 2272623406935572486, 2618561314694316038, 4563449611397624254, 4590462180997985030, 1, 3037012887550050310, 2864297905713146786, 899, 723, 723, 4526299586393798802, 4544348988811245914, 4455231218698416950, 723, 2999608239025121866, 899, 2541512328351458102, 2721462799001412722, 4553470846554863522, 4571493869258012810, 4500452087519244790, 4536445468116251462, 2290365169351999494, 0, 723, 723, 723, 723, 1, 335, 723, 1, 2137981061716434950, 1, 1, 1, 1, 723, 723, 723, 723, 723, 723, 723, 2038445318657417222, 723, 723, 1, 723, 723, 4446444059459842318, 3519740630629855238, 2947222765107396614, 3298477078649651206, 2677824038673809414, 4212582909744984070, 1, 2990794768834254234, 0, 2819419654989794742, 2828497085549710886, 723, 723, 4057819980974611510, 723, 2900686629572898150, 2693671293259926162, 2747775769381677954, 4021940820616190882, 4463451595945777394, 723, 2702730590467812710, 2676664297156456478, 4346560436552857130, 4158380980656140710, 3378649213250532810, 3037444470706769926, 4445868773173359730, 4149664576276631558] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_1_4_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_10.l suffix850 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_1_4_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_10.r suffix850 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_1_4_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_10.l suffix850 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_1_4_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_10.r suffix850 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_10.r ([140952989868862138] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_1_4_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_10.l suffix851 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_1_4_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_10.r suffix851 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_1_4_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_10.l suffix851 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_1_4_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_10.r suffix851 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_1_4_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_10.l suffix852 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_1_4_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_10.r suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_10.r ([2577250440855644538] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_1_4_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_10.l suffix853 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_1_4_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_10.r suffix853 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_10.r ([893168475964954478] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_1_4_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_10.l suffix854 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_1_4_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_10.r suffix854 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_10.r ([3260807972211824906] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_1_4_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_10.l suffix855 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_1_4_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_10.r suffix855 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_10.r ([0, 2559020357679110314] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_1_4_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_10.v) T1_9 T2_2 T3_1 T4_4 T5_10 suffix100 = some suffix857 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_2 T3_1 T4_4 T5_10 suffix101 = some suffix857
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix102)
            · exact ok_root_1_4_10_b0
            · exact ok_root_1_4_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
            · exact ok_root_1_4_10_b2
            · exact ok_root_1_4_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
            · exact ok_root_1_4_10_b4
            · exact ok_root_1_4_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_1_4_10_b6
            · exact ok_root_1_4_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_1_4_10_b8
            · exact ok_root_1_4_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_1_4_10_b10
            · exact ok_root_1_4_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
            · exact ok_root_1_4_10_b12
            · exact ok_root_1_4_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
            · exact ok_root_1_4_10_b14
            · exact ok_root_1_4_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_1_4_10_b16
            · exact ok_root_1_4_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_1_4_10_b18
            · exact ok_root_1_4_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_1_4_10_b20
            · exact ok_root_1_4_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_1_4_10_b22
            · exact ok_root_1_4_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_1_4_10_b24
            · exact ok_root_1_4_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
            · exact ok_root_1_4_10_b26
            · exact ok_root_1_4_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_1_4_10_b28
            · exact ok_root_1_4_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
            · exact ok_root_1_4_10_b30
            · exact ok_root_1_4_10_b31

theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_11.l suffix858 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_11.l ([0, 897663280557604462, 798812787089768358, 384745504665951534, 249857418111270558, 1585741891504484350, 1685409897578106878, 0, 675, 675, 675, 675, 335, 675, 335, 335, 675, 675, 675, 675, 335, 675, 335, 335, 933419398265401222, 675, 731, 675, 675, 675, 731, 675, 899, 675, 899, 675, 675, 675, 723, 675, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 1298518831463792014, 1244695538151497390, 871151856306142238, 790298169153363310, 1991153981683289830, 2018579916107411454, 0, 675, 675, 899, 675, 675, 675, 335, 675, 899, 675, 899, 899, 899, 675, 899, 675, 899, 675, 899, 899, 899, 675, 899, 675, 899, 899, 899, 899, 899, 675, 899, 899, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 899, 675, 675, 675, 675, 675, 510441673358167726, 393559189161312254, 1936811246487498750, 1982357055395835902, 1252624932196323326, 1415286158456868862, 1005864020270632390, 943015935479873270, 2278988369753010174, 2306554921599438846, 1711983580942290758, 1793496562594910206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_11.r suffix1015 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_11.r ([0, 916196339191414782, 232089146913464294, 1811980801371320318, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 731, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 2268601864109834238, 682458068549672718, 2127189124968386558, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 899, 675, 675, 675, 1857887275540365310, 610021847190986750, 1568847882295422974, 1740327260463271934, 1920084994216734718, 2082592318863994878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_1_4_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix1088 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l ([6944376299944794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_1_4_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix1089 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r ([7128948165532790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_1_4_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix1090 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l ([7287072067877210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_1_4_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix1091 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r ([7418875973704282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_1_4_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix1092 = some suffix1125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l ([0, 335, 675, 723, 723, 335, 335, 335, 335, 723, 675, 723, 723, 335, 335, 335, 335, 723, 723, 723, 723, 335, 723, 335, 723, 723, 723, 723, 723, 335, 675, 335, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1125
  | decide +kernel

theorem ok_root_1_4_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix1125 = some suffix1158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r ([0, 675, 675, 731, 731, 675, 675, 675, 675, 675, 675, 731, 731, 675, 675, 675, 675, 731, 675, 731, 731, 675, 675, 723, 731, 675, 675, 723, 731, 675, 675, 723, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1158
  | decide +kernel

theorem ok_root_1_4_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix1158 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l ([0, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_1_4_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix1188 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r ([0, 731, 731, 731, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_1_4_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix1221 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l ([403287668958157386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_1_4_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix1222 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r ([286405184803175346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_1_4_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix1223 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l ([7437043668613162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_1_4_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix1224 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r ([7604023339768170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_1_4_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix1225 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l ([0, 723, 731, 723, 723, 335, 335, 335, 335, 899, 899, 723, 723, 723, 899, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 899, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_1_4_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix1258 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r ([0, 675, 675, 731, 731, 675, 675, 675, 675, 899, 675, 899, 731, 675, 675, 731, 675, 731, 675, 723, 731, 675, 675, 723, 675, 899, 731, 731, 731, 675, 675, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_1_4_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix1291 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l ([0, 723, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_1_4_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix1324 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r ([0, 723, 731, 723, 731, 723, 731, 723, 731, 899, 731, 723, 8215343998842298, 723, 731, 723, 731, 723, 731, 723, 731, 723, 723, 723, 723, 723, 731, 723, 731, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_1_4_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix1357 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l ([6557399176514878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_1_4_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix1358 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r ([6741988196843078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_1_4_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_1_4_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix1360 = some suffix1361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r ([7093437225536518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1361
  | decide +kernel

theorem ok_root_1_4_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix1361 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l ([0, 723, 731, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 731, 723, 731, 723, 789453743523631046, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_1_4_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix1389 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r ([0, 731, 731, 731, 731, 731, 731, 723, 731, 731, 731, 723, 731, 731, 675, 723, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_1_4_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix1422 = some suffix1438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l ([0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1438
  | decide +kernel

theorem ok_root_1_4_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix1438 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r ([0, 723, 731, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 723, 723, 723, 731, 731, 723, 731, 723, 731, 723, 731, 731, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
