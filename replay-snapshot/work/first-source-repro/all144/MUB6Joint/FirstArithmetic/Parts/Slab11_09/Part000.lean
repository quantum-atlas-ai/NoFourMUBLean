import MUB6Joint.FirstArithmetic.Parts.Slab11_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_9.v).add v.v) T1_11 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 2879049213271736090, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 13, 1965012003771792774, 1, 13, 13, 0, 13, 1667906369819647198, 1235745523730234494, 753631665082646070, 6395239375568230, 13, 13, 2028871638626491438, 1650771580125764594, 0, 0, 13, 2009691758387199494, 1649891971309760126, 1802706495543848686, 1658067991372496894, 1909662949492015102, 13, 13, 13, 2370810958771424686, 2532703050870230582, 0, 13, 1748654503914503470, 1424571252814101622, 1865286299636169974, 1595299020668394502, 1172624760227602062, 1343524051757166326, 609613234830102382, 1005283488610991982, 5699910397402982, 1234307491776864254, 0, 553948685247282214, 59080741194324578, 1179949282467113802, 4782681735839182, 21, 589978083393178934, 4906171121650674, 13, 1139872508921036094, 681240336369261122, 1693463840549743694, 9, 528522654544777214, 978504462993412094, 383506073001156606, 5938698011847878, 887258458383478782, 464817797611179158, 13, 13, 13, 13, 13, 13, 2118714932872555782, 0, 13, 13, 13, 1078893591859199702, 1389351695446736614, 556634365655891446, 13, 13, 0, 13, 1, 13, 13, 1, 2217319135508639726, 2532157753575985150, 13, 13, 0, 13, 13, 13, 13, 13, 13, 1731282219934797566, 970640076514594214, 2136166382266609454, 1461110224161992062, 13, 13, 13, 13, 0, 6466377266289610, 0, 6502111779588626, 240319934358579658, 1164532354538134450, 0, 7432947509046066, 979779982649526714, 13, 0, 0, 1855488388609404398, 0, 1612294443117833782, 1216716891529989050, 2649594331545374158, 0, 2603982192230567822, 2109250854150433902, 13, 13, 0, 0, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_9.v).add T3_2.v).add v.v) T1_11 T2_9 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix135 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix135 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix135 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix135 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix135 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix135 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0, 5, 5, 402510271450446746, 2307848524935740306, 2200078793160841698, 2010725298244033678, 1551798078242028290, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_9.v).add T3_2.v).add T4_6.v).add v.v) T1_11 T2_9 T3_2 T4_6 v

theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix145 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_2_6_1 : run_root_2_6 T5_1 suffix145 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_2_6_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.l T4_6.l T5_2.l suffix147 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.l T4_6.l T5_2.l ([1774677788196863358] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_6_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.l T4_6.l T5_2.r suffix148 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.l T4_6.l T5_2.r ([1568145850452933338] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_2_6_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.l T4_6.r T5_2.l suffix149 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.l T4_6.r T5_2.l ([2080668154907442154] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_6_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.l T4_6.r T5_2.r suffix150 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.l T4_6.r T5_2.r ([1819608730027686458] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_6_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.r T4_6.l T5_2.l suffix151 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_6_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.r T4_6.l T5_2.r suffix151 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.r T4_6.l T5_2.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_6_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.r T4_6.r T5_2.l suffix152 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.l T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_6_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.r T4_6.r T5_2.r suffix152 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.l T3_2.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_6_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.l T4_6.l T5_2.l suffix152 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.l T4_6.l T5_2.l ([1180035966706908974] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_6_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.l T4_6.l T5_2.r suffix153 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.l T4_6.l T5_2.r ([0, 5, 5, 4809275515550894, 5, 5, 5, 5, 5, 5, 428586551182622198, 5921439873743730, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_2_6_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.l T4_6.r T5_2.l suffix167 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.l T4_6.r T5_2.l ([1783431107555122494] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_2_6_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.l T4_6.r T5_2.r suffix168 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.l T4_6.r T5_2.r ([0, 1170942271671417442, 418841271918631202, 1094381353378691282, 580971055367371822, 4915112623536866, 17, 454870549813795514, 5, 17, 1585272342173399762, 1031883939905533986, 2044639955253467626, 1540307183675627410, 5, 5, 1981590153167828554, 806150151708818942, 5116632464309146, 1531230018346126438, 635013856555596562, 5, 833506791097629026, 17, 1396122630808336618] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_2_6_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.r T4_6.l T5_2.l suffix193 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_2_6_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.r T4_6.l T5_2.r suffix193 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.r T4_6.l T5_2.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_6_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.r T4_6.r T5_2.l suffix194 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_9.r T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_6_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.r T4_6.r T5_2.r suffix194 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_9.r T3_2.r T4_6.r T5_2.r ([2364542402049340798] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_2_6_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.l T4_6.l T5_2.l suffix195 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.l T4_6.l T5_2.l ([2361636633925917618] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_2_6_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.l T4_6.l T5_2.r suffix196 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.l T4_6.l T5_2.r ([2316934889237707090] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_2_6_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.l T4_6.r T5_2.l suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_2_6_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.l T4_6.r T5_2.r suffix197 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.l T4_6.r T5_2.r ([2505734230243883106] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2_6_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.r T4_6.l T5_2.l suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2_6_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.r T4_6.l T5_2.r suffix198 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.r T4_6.l T5_2.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_2_6_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.r T4_6.r T5_2.l suffix199 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.l T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_2_6_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.r T4_6.r T5_2.r suffix199 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.l T3_2.r T4_6.r T5_2.r ([2820661495841420498] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_2_6_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.l T4_6.l T5_2.l suffix200 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.l T4_6.l T5_2.l ([0, 5, 2496348798091672790, 2108986616100675582, 13, 2758437184845561398] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_2_6_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.l T4_6.l T5_2.r suffix206 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.l T4_6.l T5_2.r ([0, 5, 5, 2172441468927261466, 1731519714380716274, 5, 5, 5, 1254200120300273142, 619597434049264718, 1451856834880077526, 709326138912013406, 5, 5, 13, 13, 13, 5, 5, 2479530667494587662, 2074611321603963802, 2758437433283443830, 2326558277162236410] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_2_6_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.l T4_6.r T5_2.l suffix229 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.l T4_6.r T5_2.l ([0, 2757060597634333862, 2441694522996350974, 2792306903067246590, 5, 17, 2992325298595245646, 3262163044597968478, 3491512372739006222] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_6_2_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.l suffix239 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.l ([2487227250407766642] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_6_2_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.r suffix240 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.r ([2109391075159070618] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_2_6_2_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.l suffix241 = some suffix242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.l ([2864883106894486018] ++ tail) = some tail from by
      intro tail
      rfl) suffix242
  | decide +kernel

theorem ok_root_2_6_2_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.r suffix242 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.r ([2559139710240265834] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_6_2_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.l suffix243 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_2_6_2_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.r suffix244 = some suffix245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.r ([2415293746473072050] ++ tail) = some tail from by
      intro tail
      rfl) suffix245
  | decide +kernel

theorem ok_root_2_6_2_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.l suffix245 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.l ([3071460158543427570] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_2_6_2_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.r suffix246 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.r ([2819865647725409330] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_2_6_2_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.l suffix247 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.l ([1847465414124871470] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_2_6_2_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.r suffix248 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.r ([0, 438160175996599210, 6465858347538626, 1288984264657279226, 1141170929350346418, 5, 5, 1819891239684667130, 1306823964877649074, 6317375124107014, 6722150541716550, 5771769154449166, 6422912406358946, 275614787449126238, 5931017046735674, 676574629975817378, 5337247221791242, 13, 13, 13, 13, 2424784163086268690, 1902815096149636818, 3027843923629282970, 2541991726432433102, 1124361051671416830, 26260776749019134, 1560998654874169110, 890560445698428134, 1181879287049879366, 250205842320653750, 1366411484678061370, 2879] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_2_6_2_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.l suffix281 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.l ([0, 2801244052227668802, 2494998909268810178, 3026424188587887138, 2855410342755526802, 17, 2594079332573534146, 2819259322871314234, 1891517609618182142, 1207058299236438014, 2305848818830773758, 1873503109475806654, 2188755914733288534, 1801446390190496690, 17, 2179748690639477386, 13, 13, 13, 13, 4003871736272517522, 3842129041062442826, 4138812720255948922, 4157064356346410530, 3027685695992516606, 2667925389059501750, 3423619730813308630, 3108935105651764502, 3287632878552121070, 3071494860495126126, 3458769811339025582, 3422740688623868850] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_2_6_2_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.r suffix313 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.r ([0, 2072672610556815194, 1803085918637581786, 2459982384668690122, 9, 2269820074313168258, 1883091160679371654, 2639115261230486810, 2315524737376183222, 383400945849421382, 483478889346222666, 1468900569239210850, 1316539301652900090, 1256509590812237006, 184654314826586234, 2233791010891905838, 2879, 13, 13, 13, 13, 3509399231103808682, 3100130295017673206, 3905399339659449214, 3262154818112373358, 1902621316576762994, 1254784667989785254, 2559605902992555002, 1938764592647473682, 2879, 2879, 2879, 2879] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_2_6_2_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.l suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.l ([2288476267575507914] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_2_6_2_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.r suffix347 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2180707299952163282, 2879, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_2_6_2_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.l suffix375 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.l ([2666136719706389314] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_2_6_2_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.r suffix376 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.r ([0, 2458971910621328666, 2161954289595970334, 17, 2485993492149146246, 5, 5, 17, 1756410892141770890, 1224986291326678730, 2098684343981848538, 1729389295371286050, 5, 5, 17, 2044641466247771562, 3351281843201635346, 3117411279636001134, 3850609428910830174, 3535902899256954886, 5, 5, 3490419026734084902, 3369068145066111206, 2879, 2879, 2879, 2879, 5, 2405571086616884618, 2981389603946026562, 2765357619961918482] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_2_6_2_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.l suffix408 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_2_6_2_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.r suffix409 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.l T5_2.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_2_6_2_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.l suffix410 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_2_6_2_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.r suffix411 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.l T4_6.r.r T5_2.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_2_6_2_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.l suffix412 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.l ([3289404544764401858] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_2_6_2_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.r suffix413 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.l T5_2.r.r ([3154789137496651138] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_2_6_2_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.l suffix414 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_2_6_2_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.r suffix414 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.l T3_2.l.r T4_6.r.r T5_2.r.r ([3600188104465257374] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_2_6_2_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.l suffix415 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.l ([2767488365131394262] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_2_6_2_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.r suffix416 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.l T5_2.r.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 2561202390136241822, 2066277022856891598, 3038276088320863262, 267, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_2_6_2_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.l suffix433 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.l ([0, 13, 13, 13, 13, 13, 13, 13, 3969254573321985430, 3726543979176365042, 4194144284371250222, 4005476885749869178, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_2_6_2_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.r suffix448 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.l T4_6.r.r T5_2.r.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 2879, 267, 271, 271, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_2_6_2_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.l suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.l ([3235308580156472438] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_2_6_2_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.r suffix466 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.l T5_2.r.r ([0, 5, 5, 3915519405143881138, 3744813465299030806, 5, 5, 5, 5, 5, 2281505100448922330, 3253517170990119554, 267, 5, 5, 5, 5, 13, 13, 13, 13, 5, 5, 5, 5, 3218499864286632834, 3155989999727680242, 3907567572437228186, 3628757812549564610, 5, 5, 3672651295304136962, 3790149162297702218] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_2_6_2_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.l suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.l ([3752496851689618438] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_2_6_2_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.r suffix500 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_9.r.r T3_2.l.r T4_6.r.r T5_2.r.r ([0, 4383585740689068950, 4140857554437279998, 4608501874330948190, 4347768162900742150, 5, 3843005291272597838, 4346753020441129470, 4112992519551995910, 2879, 267, 271, 271, 3464338394467792658, 3288992661410673898, 3932246400158397834, 3842473423838114486, 13, 13, 13, 13, 4609161811684299694, 4609522323160822062, 4609311397962428526, 4195551658806089882, 3979792293689018018, 4438490952728545042, 4267776379973985538, 4474001285628032818, 4501488853453894778, 4608863027699758490, 4609285120480219894] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_2_6_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.l T4_6.r T5_2.r suffix238 = some suffix532 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_9.r T3_2.l T4_6.r T5_2.r suffix239 = some suffix532
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix408)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix247)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix241)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix240)
            · exact ok_root_2_6_2_b27_b0
            · exact ok_root_2_6_2_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix242)
            · exact ok_root_2_6_2_b27_b2
            · exact ok_root_2_6_2_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix245)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix244)
            · exact ok_root_2_6_2_b27_b4
            · exact ok_root_2_6_2_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_2_6_2_b27_b6
            · exact ok_root_2_6_2_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix346)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix281)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix248)
            · exact ok_root_2_6_2_b27_b8
            · exact ok_root_2_6_2_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix313)
            · exact ok_root_2_6_2_b27_b10
            · exact ok_root_2_6_2_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix375)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
            · exact ok_root_2_6_2_b27_b12
            · exact ok_root_2_6_2_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix376)
            · exact ok_root_2_6_2_b27_b14
            · exact ok_root_2_6_2_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix415)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix412)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix410)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix409)
            · exact ok_root_2_6_2_b27_b16
            · exact ok_root_2_6_2_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix411)
            · exact ok_root_2_6_2_b27_b18
            · exact ok_root_2_6_2_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix413)
            · exact ok_root_2_6_2_b27_b20
            · exact ok_root_2_6_2_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
            · exact ok_root_2_6_2_b27_b22
            · exact ok_root_2_6_2_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix433)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix416)
            · exact ok_root_2_6_2_b27_b24
            · exact ok_root_2_6_2_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix448)
            · exact ok_root_2_6_2_b27_b26
            · exact ok_root_2_6_2_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
            · exact ok_root_2_6_2_b27_b28
            · exact ok_root_2_6_2_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix500)
            · exact ok_root_2_6_2_b27_b30
            · exact ok_root_2_6_2_b27_b31

theorem ok_root_2_6_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.r T4_6.l T5_2.l suffix532 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_2_6_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.r T4_6.l T5_2.r suffix532 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.r T4_6.l T5_2.r ([2276131719071397806] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_2_6_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.r T4_6.r T5_2.l suffix533 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_9.r T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_2_6_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.r T4_6.r T5_2.r suffix533 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_9.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_9.r T3_2.r T4_6.r T5_2.r ([0, 5, 5, 5, 5, 17, 2576347009506080330, 5, 3572833302618305102, 5, 5, 3734114232367577394, 3451078147187930434] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_2_6_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_9.v).add T3_2.v).add T4_6.v).add T5_2.v) T1_11 T2_9 T3_2 T4_6 T5_2 suffix146 = some suffix546 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_9 T3_2 T4_6 T5_2 suffix147 = some suffix546
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix152)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix151)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix149)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix148)
            · exact ok_root_2_6_2_b0
            · exact ok_root_2_6_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix150)
            · exact ok_root_2_6_2_b2
            · exact ok_root_2_6_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix152)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix151)
            · exact ok_root_2_6_2_b4
            · exact ok_root_2_6_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix152)
            · exact ok_root_2_6_2_b6
            · exact ok_root_2_6_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix193)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix167)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix153)
            · exact ok_root_2_6_2_b8
            · exact ok_root_2_6_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix168)
            · exact ok_root_2_6_2_b10
            · exact ok_root_2_6_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix193)
            · exact ok_root_2_6_2_b12
            · exact ok_root_2_6_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
            · exact ok_root_2_6_2_b14
            · exact ok_root_2_6_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix200)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
            · exact ok_root_2_6_2_b16
            · exact ok_root_2_6_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
            · exact ok_root_2_6_2_b18
            · exact ok_root_2_6_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix199)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_2_6_2_b20
            · exact ok_root_2_6_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix199)
            · exact ok_root_2_6_2_b22
            · exact ok_root_2_6_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix229)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix206)
            · exact ok_root_2_6_2_b24
            · exact ok_root_2_6_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix238)
            · exact ok_root_2_6_2_b26
            · exact ok_root_2_6_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
            · exact ok_root_2_6_2_b28
            · exact ok_root_2_6_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
            · exact ok_root_2_6_2_b30
            · exact ok_root_2_6_2_b31


end MUB6Joint.Seed0Native.Slab11_09
