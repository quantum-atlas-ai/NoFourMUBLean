import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_4.v).add v.v) T1_1 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2371567423591968110, 6152410168224814, 6688559333124914, 7278404144348058, 1079789977576938290, 342271890619923282, 8749246364707090, 279221324096969514, 8661165267781898, 891347695818991762, 5, 1182845819984140906, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1903281023175429494, 1909961656527261502, 1049347172134448366, 221168960411028974, 915967949319679358, 1291270772483956454, 0, 0, 7760844861508218, 21, 7984020581763482] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix24 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 2722144506818022018, 0, 0, 8582109660265434, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix31 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([21, 0, 106784576406780898, 1741186620703377954, 21, 458144512044530538, 1768313771348986514, 0, 0, 0, 0, 8493577201549190, 7966452647718198, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix46 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 250189571634830018, 21, 21, 0, 106705411603061846, 1524241102588009226, 60905269070465562, 7232118294481226, 7530635328641450, 467090138614880898, 5, 6774292849977458, 7513266929539026, 1192358794520664146, 953696810650563430, 7399973623670522, 0, 7241058961636250, 21, 0, 0, 7187144153742974, 0, 6810368482867890, 21, 6924185443195826, 195976959869587390, 6070750707866330, 1157904929389591694, 0, 7161998108994186, 7011760903204070, 6625402708445554, 510315356840471306, 6502155265616362, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1594570479096515590, 6941719355935738, 6817315537513298, 7170030331447786, 5, 5, 276558570595965122, 5, 5, 5, 257987230180570326, 0, 7205901700647426] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix98 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 2900561591663589890, 5, 0, 0, 3162706904950502978, 3307656438716241354, 3434645633929417134, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add v.v) T1_1 T2_4 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix110 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0, 3161575323975736542, 0, 2585071176147856982, 17, 1497517363329759426, 7116210239740418, 1633065045991180706, 0, 0, 2234030049042889034, 1378108995083950690] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_4 T3_8 T4_3 v

theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_0.l suffix124 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_0.l ([0, 5, 5, 5, 1936712125091149974, 5, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 17, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_0.r suffix145 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_0.r ([0, 4347134731825967670, 4050698038627266590, 3646006953566470702, 2382409476100184534, 3663238500341245594, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 0, 331, 331, 4051357308903915662, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 4410085101274574854, 4464852845860806702, 5, 1716544753257937422, 13, 0, 331, 331, 331, 331, 331, 331, 331, 331, 2401513722451999070, 3416552070972878910, 3218560813328204414] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_0.l suffix210 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_0.l ([0, 3109131335902425910, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_0.r suffix215 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_0.r ([0, 3627870345030742022, 3664373238625161222, 3443811661091336198, 0, 331, 331, 5, 5, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 0, 331, 3880352687428698118, 3618995156284518406, 3673266535355277318, 331, 331, 331, 3817311200256770054, 331, 4186131492665556998, 3861785126445789190, 3907084477736419334, 331, 13, 5, 13, 331, 331, 331, 331, 331, 331, 331, 3547420523446009862, 3407264919907512326, 3493245729595682822, 3852399918311649286, 3888938034777776134, 3537587929200504838, 3555971072756027398, 5, 13, 2804788198733762750, 2867667070230569662, 5, 2984949776458559718, 5, 3281831110370099382, 5, 3236874562204372998] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.l suffix284 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.l ([0, 851218085246400714, 0, 331, 331, 331, 331, 331, 1176036011663161058, 0, 331, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 261216173238430358, 567460351225912334, 49547531549378690, 0, 331, 331, 275, 275, 331, 275, 275, 331, 331, 275, 331, 275, 275, 331, 331, 331, 275, 331, 331, 275, 331, 331, 331, 331, 36036316495714542, 275, 17, 17, 2125705641434408362, 17, 17, 0, 331, 275, 331, 331, 5, 694228599917509154, 5, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 5107853643217926, 5508951261038690, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 3154103395611046438, 0, 331, 558452439665850726, 626592240923309642, 0, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_8_3_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.l suffix403 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_8_3_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.r suffix414 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.r ([2116696824183544962] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_3_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.l suffix415 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 275, 275, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_8_3_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.r suffix448 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_8_3_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.l suffix479 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.l ([0, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_8_3_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.r suffix486 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.r ([2838606004034215150] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_8_3_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.l suffix487 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.l ([0, 331, 331, 275, 275, 275, 331, 275, 275, 331, 331, 275, 275, 331, 331, 275, 275, 331, 331, 275, 275, 331, 331, 275, 275, 331, 331, 275, 275, 331, 331, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_8_3_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.r suffix520 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.r ([0, 331, 331, 275, 331, 331, 331, 275, 331, 331, 331, 275, 331, 331, 3135967239837063866, 275, 331, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 275, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_8_3_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.l suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_8_3_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.r suffix554 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_8_3_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.l suffix554 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_3_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.r suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.r ([4473161237091214158] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_3_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.l suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_8_3_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.r suffix568 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_8_3_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.l suffix569 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.l ([0, 331, 275, 275, 331, 275, 275, 17, 331, 331, 331, 331, 331, 331, 275, 275, 331, 331, 17, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_8_3_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.r suffix589 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 17, 275, 17, 17, 17, 9, 331, 331, 331, 331, 275, 331, 331, 331, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_8_3_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.l suffix608 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.l ([671265330500205690] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_8_3_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.r suffix609 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.r ([1387742012512439506] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_8_3_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.l suffix610 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_8_3_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.r suffix640 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_8_3_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.l suffix662 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.l ([99559515173821966] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_3_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.r suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.r ([2011675278733044290] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_8_3_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.l suffix664 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_8_3_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.r suffix691 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_8_3_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.l ([1630308068702922990] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_8_3_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.r suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_8_3_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.l suffix715 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_3_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.r suffix724 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_8_3_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.l suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.l ([1112715757402298958] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_8_3_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.r suffix730 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_8_3_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.l suffix730 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_8_3_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.r suffix749 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.r suffix402 = some suffix763 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.r suffix403 = some suffix763
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix414)
            · exact ok_root_8_3_0_b5_b0
            · exact ok_root_8_3_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
            · exact ok_root_8_3_0_b5_b2
            · exact ok_root_8_3_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
            · exact ok_root_8_3_0_b5_b4
            · exact ok_root_8_3_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_8_3_0_b5_b6
            · exact ok_root_8_3_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
            · exact ok_root_8_3_0_b5_b8
            · exact ok_root_8_3_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_8_3_0_b5_b10
            · exact ok_root_8_3_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
            · exact ok_root_8_3_0_b5_b12
            · exact ok_root_8_3_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_8_3_0_b5_b14
            · exact ok_root_8_3_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix609)
            · exact ok_root_8_3_0_b5_b16
            · exact ok_root_8_3_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_8_3_0_b5_b18
            · exact ok_root_8_3_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_3_0_b5_b20
            · exact ok_root_8_3_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_8_3_0_b5_b22
            · exact ok_root_8_3_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_8_3_0_b5_b24
            · exact ok_root_8_3_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_8_3_0_b5_b26
            · exact ok_root_8_3_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_8_3_0_b5_b28
            · exact ok_root_8_3_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix749)
            · exact ok_root_8_3_0_b5_b30
            · exact ok_root_8_3_0_b5_b31

theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_0.l suffix763 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_0.l ([0, 2289345245268612970, 0, 331, 331, 5, 331, 275, 275, 275, 275, 331, 331, 331, 275, 275, 275, 331, 331, 331, 331, 275, 331, 275, 331, 331, 331, 331, 5, 275, 2541898376064865490, 550181619156121142, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 275, 1902361244425386106, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 3968092351410204870, 3626711505614925830, 2927674005298566626, 0, 275, 275, 275, 275, 275, 275, 275, 275, 5, 275, 275, 653073574646511094, 275, 275, 275, 17, 4238510677879902214, 17, 275, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 5, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 5, 406813257324557970, 0, 331, 331, 5, 275, 21, 275, 21, 275, 331, 331, 5, 275, 140524722877101966, 275, 5, 275, 331, 331, 331, 331, 331, 331, 331, 331, 0, 275, 5, 5, 275, 275, 275, 275, 5, 275, 275, 5, 5, 5, 5, 5, 5, 5, 5, 919801381290767590, 0, 331, 331, 331, 275, 5, 5, 972982264298206550, 1176049004794868834, 331, 331, 331, 5, 5, 0, 275, 275, 275, 275, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_8_3_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix973 = some suffix1006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l ([0, 331, 331, 275, 331, 275, 275, 275, 275, 331, 331, 331, 331, 275, 275, 275, 275, 331, 331, 331, 331, 275, 275, 275, 275, 331, 331, 331, 331, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1006
  | decide +kernel

theorem ok_root_8_3_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1006 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r ([0, 331, 331, 331, 331, 275, 331, 275, 331, 331, 331, 331, 4168064454902734854, 275, 331, 275, 331, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 275, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_3_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1039 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l ([0, 3100388362750521894, 3492455767443730438, 5, 3308080870081941510, 275, 275, 275, 275, 5, 3762390167625150470, 5, 3564504471326781446, 275, 275, 275, 275, 331, 331, 5, 275, 275, 275, 275, 331, 331, 5, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_8_3_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1070 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r ([0, 703, 703, 719, 719, 275, 703, 275, 703, 3807715757109956614, 3862031035133681670, 3600761383319523334, 3655023953437528070, 275, 275, 275, 719, 331, 703, 3020794593453584390, 703, 275, 331, 275, 703, 331, 3484414177721655302, 3281620956693729286, 3362834828795908102, 275, 331, 275, 3371885879750627334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_8_3_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1103 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_8_3_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1136 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_8_3_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1169 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_8_3_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1202 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_8_3_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix1235 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l ([0, 331, 331, 4148895477073932294, 331, 275, 275, 275, 275, 17, 17, 331, 331, 331, 331, 331, 331, 275, 275, 331, 331, 3960170388284313606, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_8_3_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix1258 = some suffix1259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r ([4392690256884432902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1259
  | decide +kernel

theorem ok_root_8_3_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix1259 = some suffix1260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l ([3690244561436061702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1260
  | decide +kernel

theorem ok_root_8_3_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix1260 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r ([3753786546238464006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_8_3_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix1261 = some suffix1294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1294
  | decide +kernel

theorem ok_root_8_3_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix1294 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 17, 275, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 331, 331, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_8_3_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix1327 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_8_3_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix1360 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_8_3_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix1393 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_8_3_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1424 = some suffix1457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1457
  | decide +kernel

theorem ok_root_8_3_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1457 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l ([0, 331, 5, 331, 331, 5, 5, 331, 5, 331, 275, 5, 5, 331, 331, 331, 5, 331, 331, 331, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_8_3_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1478 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r ([0, 331, 331, 5, 703, 331, 331, 703, 703, 331, 331, 5, 3138089798958444550, 331, 331, 2903990810740994054, 3003025747677843638, 331, 331, 5, 2588852911558558270, 331, 331, 2129855185121743470, 703, 331, 331, 5, 5, 331, 331, 331, 2687861734691979798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_8_3_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1511 = some suffix1544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 331, 331, 331, 331, 331, 275, 275, 331, 331, 331, 331, 331, 331, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1544
  | decide +kernel

theorem ok_root_8_3_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1544 = some suffix1577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r ([0, 331, 331, 275, 331, 275, 331, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1577
  | decide +kernel

theorem ok_root_8_3_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1577 = some suffix1610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 331, 5, 1256500445258183678, 275, 275, 275, 275, 331, 275, 5, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1610
  | decide +kernel

theorem ok_root_8_3_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1610 = some suffix1643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 331, 331, 703, 275, 275, 275, 275, 275, 331, 275, 331, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1643
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
