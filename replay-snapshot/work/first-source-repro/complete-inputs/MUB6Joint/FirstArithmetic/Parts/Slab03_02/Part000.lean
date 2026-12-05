import MUB6Joint.FirstArithmetic.Parts.Slab03_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_2.v).add v.v) T1_3 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 7796694952962570, 8303123521304986, 2146390728111036146, 0, 0, 9, 9, 0, 9, 3270304394925768702, 1939796847094667906, 0, 1598055428452384454, 1868051495179337182, 5, 1426742746521763718, 1696782776533958262, 908794116547239934, 5, 5, 0, 2020790994766244990, 1, 1840602977666837750, 2020482848043248694, 971391228653539326, 1, 2327418124595003102, 1967077670399254526] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix31 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 2858072830531082234, 855294865298886422, 0, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix40 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 8230550613577118, 0, 0, 2706150977865760670, 0, 2282821512476000254, 1967200548919697006, 0, 2715404356055949118, 2940434262677675830, 0, 1715746182426886118, 2157010899490054086, 1400344813357768614, 1923034662075211622, 918732203494637414, 1823129306949586302, 855242750165143302, 21, 1913394762003406454, 855489100974202878, 1670437790737637078, 189149818940825574, 2400187068631638014, 1535575346102222846, 2220271326974263206, 1152918516627316582, 2120463184112561774, 1044631033889071078, 0, 2048880510377828182, 2093432979233828374, 2310167852307468006, 2300659688067706302, 477379404869332950, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_2.v).add T3_3.v).add v.v) T1_3 T2_2 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix78 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 0, 1026614683832107006, 3442967785796279814, 2317736919070416110, 0, 1, 1, 0, 387129872722948094, 881611425193115646, 21, 224376377252564990, 21, 0, 1, 1, 21, 1, 6959731413085454, 21, 1, 6133181860261654, 0, 21, 21, 21, 21, 21, 21, 21, 0, 3361217089943175166, 1, 0, 1695343055235907582, 7144922512391154, 0, 1, 1, 5443643000053526, 1, 1179951468409994686, 1, 580972270908084142, 1, 1, 1729390313053752486, 0, 21, 6573726080092394, 5712546960116050, 6063793169549690, 21, 21, 4943258221562378, 21, 2485994221754215282, 860512125273352610, 0, 21, 6916610121673170] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix141 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0, 3075041321803587062, 2741898557606321798] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_2 T3_3 T4_11 v

theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix145 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix145 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix145 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix145 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix145 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_4 ([0, 3066095823973522846, 3467153186626739950, 3674458961555234694, 3565515875639368878, 3781530061874666782, 3065963813003959838, 3318085814982704846, 3871778336191553046] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_3_11_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.l T4_11.l T5_5.l suffix155 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.l T4_11.l T5_5.l ([2651694392980544878] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_3_11_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.l T4_11.l T5_5.r suffix156 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.l T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_3_11_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.l T4_11.r T5_5.l suffix156 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.l T4_11.r T5_5.l ([2498695073735122302] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_3_11_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.l T4_11.r T5_5.r suffix157 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.l T4_11.r T5_5.r ([1859219300393426278] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_3_11_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.r T4_11.l T5_5.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.r T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_3_11_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.r T4_11.l T5_5.r suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.r T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_3_11_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.r T4_11.r T5_5.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_3.r T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_3_11_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.r T4_11.r T5_5.r suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_3.r T4_11.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_3_11_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.l T4_11.l T5_5.l suffix158 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.l T4_11.l T5_5.l ([2363860217910796190] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_3_11_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.l T4_11.l T5_5.r suffix159 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.l T4_11.l T5_5.r ([1562228581566783262] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_3_11_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.l T4_11.r T5_5.l suffix160 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.l T4_11.r T5_5.l ([2147608245341052926] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_3_11_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.l T4_11.r T5_5.r suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.l T4_11.r T5_5.r ([837325083855822822] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_3_11_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.r T4_11.l T5_5.l suffix162 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.r T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_3_11_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.r T4_11.l T5_5.r suffix162 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.r T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_3_11_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.r T4_11.r T5_5.l suffix162 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_3.r T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_3_11_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.r T4_11.r T5_5.r suffix162 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_3.r T4_11.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_3_11_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.l T4_11.l T5_5.l suffix162 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.l T4_11.l T5_5.l ([2931154626004655710] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_3_11_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.l T4_11.l T5_5.r suffix163 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.l T4_11.l T5_5.r ([2327646145863490998] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_3_11_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.l T4_11.r T5_5.l suffix164 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.l T4_11.r T5_5.l ([0, 1, 2481120384670244614, 1, 3228049454212849214, 5, 1, 2976796942677319358, 3557057916437536246, 5, 3390934610715434918, 2796732276594106238, 2625594919892729814, 3674221892169899798, 3075348910089182774, 3827220563177340926, 3057360358931963718] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_3_11_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.l T4_11.r T5_5.r suffix181 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.l T4_11.r T5_5.r ([0, 1796679026819997286, 2013106259913661990, 1670832224792575566, 2408957160907087166, 2120849475143474734] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_3_11_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.r T4_11.l T5_5.l suffix187 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.r T4_11.l T5_5.l ([3209740387430177846] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_3_11_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.r T4_11.l T5_5.r suffix188 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.r T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_3_11_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.r T4_11.r T5_5.l suffix188 = some suffix192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.l T3_3.r T4_11.r T5_5.l ([0, 3718638168182889878, 5, 3299724092621462902] ++ tail) = some tail from by
      intro tail
      rfl) suffix192
  | decide +kernel

theorem ok_root_3_11_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.r T4_11.r T5_5.r suffix192 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.l T3_3.r T4_11.r T5_5.r ([0, 2597373923725155446] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_3_11_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.l T4_11.l T5_5.l suffix194 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.l T4_11.l T5_5.l ([0, 2589048986598031070, 2886013582473444990, 2490084023746051926, 3246187323779456774, 2768867482411212358, 9, 2417595584359423526, 2723778949577670358, 3066148402108399094, 2724270757693144718, 3147459984254574142, 3435355739471093350, 3102476549840969414, 2606755221204929926, 9, 9, 2912920985647324622] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_3_11_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.l T4_11.l T5_5.r suffix212 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.l T4_11.l T5_5.r ([0, 1832769842474655502, 5, 1814553373949968094, 828661348262141598, 2138557572427292294, 1355081102129110366, 2076157263802080902, 2445056832801086862, 2066780920455405022, 1125898472764677366, 2382041956751703590, 1382603999584271518] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_3_11_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.l T4_11.r T5_5.l suffix225 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.l T4_11.r T5_5.l ([0, 1, 2328033421676412926, 1, 1, 2669726606397808334, 1, 2291512292489838286, 1, 2642599755536064470, 1, 3120261639963549326, 2625393506663333758, 2427164226378088446, 3565915821782212406, 3075472226519097254, 1, 0, 1, 1, 1, 1, 1, 3408878481567080430, 1, 1, 3664924559175360510, 1, 1, 3345335801927786318, 1, 1, 3664559701544501246, 1, 9, 2525760556138343982, 2363665707248668558, 3299777159673912862, 2903860795086118590, 0, 1, 1, 1, 1, 1, 3335902258449747638, 1, 1, 3655156867007201166, 1, 3362563431148678694, 1, 1, 3645797987240685286, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_3_11_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.l T4_11.r T5_5.r suffix280 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.l T4_11.r T5_5.r ([0, 1436628868394917846, 21, 927572336864215038, 21, 1967314839101513222, 1098331561360629038, 1498861227428814614, 179685241701539390, 1382366105037045758, 171135760043769582, 864135308689301502, 21, 1787215246146936686, 657084870190702142, 1255337431700684798, 8047443380354542, 1760904972385959590, 756602677173697742, 1265508541382123294, 21, 0, 2444942638227397990, 5, 2273832103336484342, 1292408334271388806, 5, 2507949189640494614, 1670570188329721022, 2336803496122130126, 1265325343951035718, 5, 5, 2525290842189471190, 1660903463019617398, 2652617827261037870, 2490487940229479798, 1553739553612397330, 2796188044418358486, 5, 2715131849767656806, 1688733674310212522, 2742645950635056590, 1850977463459888034, 2580560043993063014, 1535725275076811698, 2895232180336729478, 2012861189029108714, 2805124823120879174, 1670666679337622622, 999797400841288910, 0, 2021647927587380950, 720574206990908702, 2327123431021092286, 5, 2048537772540567550, 585387293548748342, 1, 21, 2353951703444758182, 1228434788176633110, 1, 467102211478920742, 2256300347566398950, 1161926094351137562, 1887004538604232358, 576457705277106986, 2571007556554071638, 1184444642326780966, 2291722249041911806, 360285507571416254, 2319350819164077878, 1071854213212871634, 1895835892892839934, 297234605513485342, 2651922979046301590, 1044771704280194366, 2327157601638768638, 8793887942696494, 36026780624477550, 1688707009656757998, 540430298254400814, 1062723833075789822, 8600596254346414, 0, 2642890164044684942, 1778577577380683126, 2489732532212416406, 1364272791519501870, 2768503002770710014, 2021147585397398702, 2669230288432799406, 1732794115680116022, 2759587938760646142, 1994636177293975126, 2669405952100802262, 1598275472687374150, 2957487206987521710, 2201150995835133286, 2903188976309378998, 1930737200756956694, 2805221468064570718, 1968071182192712790, 2706194812302458414, 1625797404622765198, 3030155562554899958, 2138891772665797782, 2985040264005017342, 1778630130818620742, 2903904921580379390, 2211116156885449974, 2840810374533488030, 1841970366445649366, 3092805769465732470, 2381971991784594806, 3083631341364395598, 2057651237481881206, 0, 747596633205660618, 126099902194424818, 5, 620792414524677002, 936642452977097870, 8962675149437474, 144097051594988846, 21, 1309737629503200218, 242745544932334098, 773695113934150726, 8144742206904746, 17, 630502188641122794, 21, 1080862851138173546, 477380467147151978, 8610269669291954, 1256502828102015666, 720574352550992554, 21, 1211467497547504450, 252200924008061042, 495395217340488570, 8540102578837514, 0, 2237249306623279102, 639219648692232054, 1, 21, 2506801626254155718, 1273220340310351374, 1, 421617979256479646, 2498040407771398142, 1053058400243654654, 1, 430958926780710910, 2731585903402434558, 1480034362475945790, 1, 862355153263861758, 2517113592970264478, 1071854341608914174, 2147404500927049726, 63047510386986454, 783, 783, 783, 783, 2741625346147389118, 783, 2489093458503446526, 170852614716051454, 783, 783, 783, 783, 0, 21, 21, 21, 8047821974649754, 21, 21, 21, 21, 21, 7788697688890542, 21, 21, 21, 8908486009498026, 21, 21, 21, 8557286751238650, 21, 7787259773839674, 21, 8864694145477258, 21, 21, 21, 783, 21, 783, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_3_11_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.r T4_11.l T5_5.l suffix487 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.r T4_11.l T5_5.l ([0, 21, 3291007816453594390, 3417139683690290726] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_3_11_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.r T4_11.l T5_5.r suffix491 = some suffix496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.r T4_11.l T5_5.r ([0, 5, 5, 2786767944145706142, 2012360314510645986] ++ tail) = some tail from by
      intro tail
      rfl) suffix496
  | decide +kernel

theorem ok_root_3_11_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.r T4_11.r T5_5.l suffix496 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_2.r T3_3.r T4_11.r T5_5.l ([0, 5, 3020246944799792806, 3952711110720757454, 3317870904297397678, 4258374939758936062, 3416518752840195830, 5, 3681422346142358814, 3889309129546096350, 3502378077185384246, 3492438200574959614, 3753770648543960366, 4175758813686669022] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_3_11_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.r T4_11.r T5_5.r suffix510 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_2.r T3_3.r T4_11.r T5_5.r ([0, 5, 2317896741606661534, 5, 1920973207599324918, 556831633047559598, 0, 5, 5, 5, 5, 2930473933775838526, 2030092967770856354, 5, 5, 0, 2596548207043419574, 5, 1, 1236373593537912070, 2786305686156352814, 5, 2677876033083940414, 1210230784988814350, 5, 2867133165049224726, 1669615873377180710, 2749494045557399462, 998183705459563814, 3028620997990292766, 5, 3009955697556200990, 1740354470862134294, 1016853155134053354, 5, 0, 5, 5, 2803801904994328014, 5, 5, 3038077170623716862, 2371782118406626478, 3010712594060156582, 2191347982681513270, 5, 3109352101889711582, 5, 3128676520705400166, 2345336316876561370, 3110415788742286878, 2119984846276140110, 5, 5, 3190891510560202038, 5, 3353671946901429790, 2543340944552369286, 3416379311253364526, 2344909968156663086, 3389173189304130902, 2686884541641006042, 3442776640428449294, 2569421644489563214, 0, 5, 5, 1245917834890976162, 5, 5, 5, 935982773007555122, 8373329417664434, 5, 1597924008127371938, 449937559213054058, 1079851919251348194, 8224070529603594, 5, 1560985133979277922, 5, 0, 2722341343530589846, 1731883995559370006, 1, 1235907726865866270, 5, 5, 2965131351847608246, 1902642815377088006, 1, 1397395593495584638, 3108762909874855598, 2235390321712176430, 1937277887723871798, 783, 783, 783, 783, 3208378186651934214, 2163930467022150702, 3243479086437244790, 1775767927815937318, 783, 783, 3135722062896398334, 783, 3527623865574367030, 2379628560458456342, 3481571921047633918, 2000073187303366302, 0, 538826348777446242, 6882641052031818, 637536387914013734, 7296091607914842, 87455153615453206, 21, 5, 861528931764140922, 17090369162320490, 7814425626052466, 7233823486990738, 21, 889852059044551170, 5, 78491935567976978, 9, 783, 7594729366685626, 783, 21, 1024511738978040482, 7129232526849986, 501276146320079474, 6565861969315722, 3055968068426537898, 5, 2991791937624743102, 1506114891998567010] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_3_11_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_3.v).add T4_11.v).add T5_5.v) T1_3 T2_2 T3_3 T4_11 T5_5 suffix154 = some suffix650 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_2 T3_3 T4_11 T5_5 suffix155 = some suffix650
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix156)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix156)
            · exact ok_root_3_11_5_b0
            · exact ok_root_3_11_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix157)
            · exact ok_root_3_11_5_b2
            · exact ok_root_3_11_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_3_11_5_b4
            · exact ok_root_3_11_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_3_11_5_b6
            · exact ok_root_3_11_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix160)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix159)
            · exact ok_root_3_11_5_b8
            · exact ok_root_3_11_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix161)
            · exact ok_root_3_11_5_b10
            · exact ok_root_3_11_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
            · exact ok_root_3_11_5_b12
            · exact ok_root_3_11_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
            · exact ok_root_3_11_5_b14
            · exact ok_root_3_11_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix187)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix164)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix163)
            · exact ok_root_3_11_5_b16
            · exact ok_root_3_11_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
            · exact ok_root_3_11_5_b18
            · exact ok_root_3_11_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix188)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix188)
            · exact ok_root_3_11_5_b20
            · exact ok_root_3_11_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix192)
            · exact ok_root_3_11_5_b22
            · exact ok_root_3_11_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix487)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix225)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix212)
            · exact ok_root_3_11_5_b24
            · exact ok_root_3_11_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_3_11_5_b26
            · exact ok_root_3_11_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix496)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix491)
            · exact ok_root_3_11_5_b28
            · exact ok_root_3_11_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix510)
            · exact ok_root_3_11_5_b30
            · exact ok_root_3_11_5_b31

theorem ok_root_3_11_6 : run_root_3_11 T5_6 suffix650 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_6 ([0, 8742583451417522, 0, 21, 8469630378117490, 21, 0, 7532881712064602] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix658 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix658 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix658 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix658 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix658 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix145 = some suffix658 := by
  have h12 : allH [] run_root_3_11 suffix658 = some suffix658 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix78 = some suffix658 := by
  have h12 : allH [] run_root_3 suffix658 = some suffix658 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix658 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 4607847605404777018, 0, 0, 4336974574417515770, 0, 0, 3591798929173256626, 4530629039320611894, 0, 3906426406069869402, 2527587827466639446] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix670 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 17, 2667010587413993322, 17, 2081577820446561906, 2225824949707994722, 0, 2136408266303968810, 0, 3134513113141806674, 0, 17, 2549899405093082338, 2540997758753338650, 0, 13, 13, 0, 0, 3860490876544573670] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix691 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 708388952638474026, 1477497336259978714, 1469435716970906914, 933982350463157166, 1793145134428124810, 1325285344724280586, 1649738031501010178, 0, 1569165819698001106, 1006462157057913742, 1497011468913636466, 1650274593200018698, 1173156915594662862, 0, 2081960450648597254, 1740258625166074078, 17, 1883863639972192966, 2118068412257354582, 1803361796213850454, 0, 13, 1767632066784915686, 2316358737797010474, 2019516986719433270, 2064509001903362934, 13, 1767614474263470510, 13, 2227025462076530694, 2289363527951365290, 2019525782418379502, 13, 0, 2083190967536975878, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix728 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 17, 1432390259141690658, 0, 0, 0, 896646569898076162, 1199473950750663858, 1159662842321450170, 644022571446413962, 392216971814471634, 1694940244146020926, 9, 0, 1335003997417907134, 1218402953955341362, 1686240697693684190, 9, 1059976617022391386, 0, 0, 1524595123856569522, 0, 6583651439297866, 1262947433283715214, 0, 1785716834306846774, 1839760029407605014, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix758 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1215978980451912618, 0, 364799463487748010, 284997253618917854, 6564766121481634, 7303861365731982, 1130727905349292278, 1551220514665054214, 385104329167548422, 1106252144122527750, 0, 1, 1, 0, 4809585251511486, 0, 6019795760023194, 0, 5532106786572042, 105055655972013394, 6301447114680178, 132754192121193994, 6354128454690466, 6723736210490650, 21, 21, 762215682671846450, 915747157047247550, 681805944905762042, 817213086788813774, 6187106530230926, 159758232060477614, 6767343718056918, 151199337196577366, 312194403875644754, 5685746080703850, 21, 21, 6907960535852786, 79485001239241502, 7153932588361170, 0, 6820025049559934, 7207250769658254, 21, 7462114237563630, 21, 7743511543964746, 5030411120454082, 5791264929040018, 21, 21, 789874606338662742, 0, 1388369657561760206, 1469786371884548278, 9, 925052955255513094, 1, 9, 889727794196783134, 9, 402767571862389238, 9, 908103188993417222, 7523051285049446, 0, 565318906612576262, 1, 79352256686731270, 574897852013797382, 5, 493920941696692230, 21, 34879166821314566, 6943274009715006, 1, 1, 1, 368246883328000006, 447223373888824118, 276702391869301478, 7004940923609526, 7303964985418350, 0, 0, 1033201438712217990, 925554611787850454, 529440369241563142, 295587285760336158, 358875192234426934, 8038335446942070, 7976754264253118, 8152702011834878, 6873090040366186, 1326735373298024454, 1434909630711971846, 1025223085954539526, 1016277321945612302, 1043571262748073990, 1, 710428199076790278, 809498560459661318, 718019584432710134, 574273926752723486, 619467990707896854, 151489496413216774, 7576712940740750, 34721335915913222, 0, 0, 0, 7932800038232806] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix872 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([870305189821675758, 0, 0, 7452501048702738, 0, 21, 7874481946702678, 8283921321414830, 8178368204886542, 0, 413625686120448006, 8389818256883734, 341550706276868102, 8662660034330958, 0, 8029435876131798, 1939514823186956294, 1993742753370816518, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix893 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3907163701039329462, 0, 0, 3307569983705314410, 5, 0, 1777829746135003462, 9, 9, 1174338479396484346, 1, 1300346988591509510, 1, 1741664480942617070, 0, 5, 5, 5, 2714406824177561718, 9, 5, 1273505606359053418, 1, 5, 2273141756406697990, 1849803657038524846, 5, 2036601354629150906, 0, 386081284624971682, 1124486819895833882, 0, 9, 494220452240004882, 1246084044135855290, 5, 385580109446248346] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix930 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([8161853122709626, 3587315226212563046, 0, 0, 9, 9, 2455830616411733234, 0, 9, 9, 9, 9, 710129351562107682, 1561318279658818566, 9, 1182840100769356274, 9, 0, 9, 9, 9, 9, 9, 845228492750731866, 9, 9, 5, 1326902495107348778, 1515895315422894266, 9, 9, 9, 2269820785201126486, 0, 566251885630008878, 1043422253999476038, 0, 764251711927110934, 250331528904940442, 1263878565911849998, 1488759351268928386, 7093417836695270] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_3.v).add T2_2.v) T1_3 T2_2 L3 L4 L5 suffix0 = some suffix972 := by
  have h12 : allH [] run_root suffix972 = some suffix972 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab03_02
