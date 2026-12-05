import MUB6Joint.FirstArithmetic.Parts.Slab05_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_5.v).add v.v) T1_5 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3265117251983234486, 0, 0, 2424926862779085742, 2361946879807189758, 2228224946380046342, 1, 0, 0, 0, 0, 9, 0, 9, 0, 0, 9, 0, 0, 9, 9, 9, 9, 9, 0, 9, 3473143050723646486, 2937492502199925274, 5, 9, 2181565528022185946, 2226302431262669114, 2506281943335695858, 2434224374941742738] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix34 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 2740442573683290454, 2623384176543396038, 1, 2713069012811468806, 1, 1, 1, 3553680760704987142, 0, 1, 3986969907046684282, 3564475966760306554, 3414959977820944490, 13, 1, 3173509940127699366, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix54 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 1, 0, 3643523616965586950, 0, 1, 3870862823075647494, 13, 4087272416541675526, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix64 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3501504736697267802, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix67 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2586925681819074566, 1, 0, 0, 0, 3047517435274690506, 1688213247961362430, 2534339124137266790, 3808809300547862702, 3574758588282257774, 3001863785932898310, 3011073183599247366] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix79 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3073375494644146182, 2875551525447942150, 1, 1, 1, 2480014454001536246, 3446601635802664958, 2388919742423617534, 1310271661078114302, 2597736964728192942, 2840434365568794342, 2030628806335585894, 2777759242738736662, 2876394155037171142, 3084084435558079290, 3611006849472799534, 3935732576349746046, 0, 0, 3673304904620630022, 3587898649075589126] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix100 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2894808075925986806, 3074428831101099542, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix104 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 3216070072427566218, 0, 2567059359617467858, 1621303333994678282, 0, 0, 9, 5319767220247002, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix114 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 2199580853780635654, 0, 1568628408477180214, 86192176789402478, 918989409795203882, 0, 6371081143911930, 6283016300247082, 262381480551278366, 0, 2822001749890437334, 2767808805889643222, 0, 3873104014394151914, 1927611009188140730] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix130 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 2650847303120130054, 2632938294349927102, 2722843479293038742, 2497707263541202950, 2749856358114267350, 2533762491671498758, 0, 2299443739573096526, 2461502544770241214, 2047418073811570694, 2317334751775560542, 1777167031846752486, 21, 0, 2713475571589279750, 2542470383312855046, 2731199991002959878, 2569368955908112390, 0, 2424999274669412510, 2101030063088267270, 1758237839487619526, 2208483453056774806, 1839566515713429646, 645901508110640250, 1883872436224975038, 0, 1873504577654229714] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix159 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([21, 8240610802263458, 8961890810148818, 0, 1, 0, 1759371942815485958, 1363143325524135942, 7558551818430906, 0, 0, 1921167123146907654, 1650828257866997766, 21, 0, 0, 5, 0, 2956449421958583410, 2758466689329796770, 0, 5, 0, 2559807139203782434, 2864296513420765514, 1891519951694256978] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_11.v).add v.v) T1_5 T2_5 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix185 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix185 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([8645698948030862, 108041627743551494, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix188 = some suffix190 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([0, 2904616760122544954] ++ tail) = some tail from by
      intro tail
      rfl) suffix190
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix190 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([2786994354684698422] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix191 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([0, 8415929942304874, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix194 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([0, 2273419194378754898, 0, 5, 0, 3109897114096768130, 5, 4572118292260460978, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

noncomputable def run_root_11_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_11.v).add T4_10.v).add v.v) T1_5 T2_5 T3_11 T4_10 v

theorem ok_root_11_10_0 : run_root_11_10 T5_0 suffix203 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_0 ([0, 3517316885423992342] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_1 : run_root_11_10 T5_1 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_2 : run_root_11_10 T5_2 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_3 : run_root_11_10 T5_3 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_4 : run_root_11_10 T5_4 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_5 : run_root_11_10 T5_5 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_6 : run_root_11_10 T5_6 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_7 : run_root_11_10 T5_7 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_8 : run_root_11_10 T5_8 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_9 : run_root_11_10 T5_9 suffix205 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_11_10_10 : run_root_11_10 T5_10 suffix205 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_10 ([0, 5, 0, 5, 2615239827993401682, 2399415216040319818] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_11_10_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.l T4_10.l T5_11.l suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.l T4_10.l T5_11.l ([4567441667594589578] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_11_10_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.l T4_10.l T5_11.r suffix213 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.l T4_10.l T5_11.r ([4237894941261578806] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.l T4_10.r T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.l T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.l T4_10.r T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.l T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.r T4_10.l T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.r T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.r T4_10.l T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.r T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.r T4_10.r T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.l T3_11.r T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.r T4_10.r T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.l T3_11.r T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.l T4_10.l T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.l T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.l T4_10.l T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.l T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.l T4_10.r T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.l T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.l T4_10.r T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.l T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.r T4_10.l T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.r T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.r T4_10.l T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.r T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.r T4_10.r T5_11.l suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.l T2_5.r T3_11.r T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.r T4_10.r T5_11.r suffix214 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.l T2_5.r T3_11.r T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_11_10_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.l T4_10.l T5_11.l suffix214 = some suffix265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.l T4_10.l T5_11.l ([0, 5, 5, 5, 3072474647543945042, 5, 5, 5, 3672161242161616514, 5, 5, 5, 2505429472845503042, 5, 5, 5, 0, 5, 5, 5, 3224954808192473682, 5, 5, 5, 4545428388843624498, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2054840322290097558, 5, 5, 5, 3028268382458748030, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix265
  | decide +kernel

theorem ok_root_11_10_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.l T4_10.l T5_11.r suffix265 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.l T4_10.l T5_11.r ([0, 17, 4607971673517193098, 4273922886573139946, 3787533363657948310, 2936353548811054034, 4607961696613776606, 3976684340730178846, 3589374321529211958, 3868598430307036422] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_11_10_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.l T4_10.r T5_11.l suffix275 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.l T4_10.r T5_11.l ([0, 2648125075320846410, 2569668193857574530, 3652867896562538162, 2801247375415461866, 1803774413540169994, 1909534470588079254, 2164431707430721754, 0, 1992864454492035058, 2603088589115075034, 1622989112443484162, 17, 2614800938363262666, 4246902769816918082, 2344075225471432354, 3161534907585472578, 5, 4192859187465046306, 2802958602028382034, 17, 1488645464709405170, 1477188197909249774, 916196246543145618, 1342080174226246886, 1231, 2846528533797281670, 1605713061509863826, 1231, 5, 17, 5, 3413735890043477494, 2073612613836610050, 2738195911495445558, 1506449632446650914, 0, 2010228311024686786, 2612095555629320266, 312019409164450570, 17, 1033087929976945146, 1837476029357435826, 672144650992183802, 1630310403557526250, 1667523730987317866, 17, 5, 3472283282023038526] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_11_10_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.l T4_10.r T5_11.r suffix324 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.l T4_10.r T5_11.r ([0, 3422742762781845642, 17, 0, 17, 3571360914587150666, 17, 17, 17, 17, 3062453538655005806, 3089474839983168410, 2684151547846159266, 3224583451422886890, 17, 2558051316373638114, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_11_10_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.r T4_10.l T5_11.l suffix341 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.r T4_10.l T5_11.l ([0, 5, 4609578230284858914, 5, 5, 5, 0, 5, 21, 5, 4609401672459777754, 5, 5, 21, 5, 5, 5, 4303419862018956242, 5, 21, 5, 4610033745361017354, 5, 5, 5, 5, 5, 5, 5, 4610209812746607710, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_11_10_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.r T4_10.l T5_11.r suffix373 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.r T4_10.l T5_11.r ([0, 4608889288288844862, 0, 4608006280746526834, 4563509823221369982, 4607741148497726726, 4138891626656799822, 4608634123142679314, 4607504298063375470, 4463142003750595982, 4607636724822576606] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_11_10_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.r T4_10.r T5_11.l suffix384 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.l T3_11.r T4_10.r T5_11.l ([0, 3137640861383267858, 4608646509201901066, 3896035714054006402, 9, 0, 5, 5, 2399353988240643450, 9, 9, 5, 5, 5, 5, 1993994434005440338, 9, 5, 9, 2471675078253745858, 5, 5, 5, 5, 9, 0, 3353857452205413786, 4608627993950594738, 3218274929502164282, 4607550949020788354, 4421786741157925930, 4609304760084801106, 4250100482787890158, 4608715670700975650, 5, 4608254168536917906, 3654631511841854954, 4607322104573372330, 5, 21, 9, 4608390266849101530, 1283, 1231, 1275, 1231, 3444381614283429874, 1271, 1271, 1271, 5, 4608024920596687942, 2947777099152234770, 4066757619902082086, 5, 4608970027605617138, 4195801891323639842, 4608235776824977986, 2200619742975425130, 0, 2830332043010827618, 3715477531901544162, 3026426621884331834, 3880136947814163438, 4472899853981234690, 3406599280299820058, 4228887703791195602, 3805549313978673122, 9, 4580687186465265370, 1275, 1239, 1514726798595934442, 2040139390186994462, 1275, 1275, 1275, 1275, 2631751446949378394, 3233591706383985426, 2198653816962247018, 2738195730478910074, 3798684817089914938, 4373265967152757370, 3433005116756428890, 3688455061731007010, 9, 0, 9, 9, 9, 4304859009414272906, 4609725898522970418, 9, 4348068768416090410, 9, 9, 9, 21, 9, 4446822745294588178, 9, 0, 9, 9, 9, 9, 9, 9, 9, 4086411595443353890, 9, 3869746403919509794, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2957082790027336234, 4607858429829463926, 2893426417197112382, 3580369271674597006, 4032615051295378558, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_11_10_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.r T4_10.r T5_11.r suffix513 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.l T3_11.r T4_10.r T5_11.r ([0, 4571160383065114618, 3598383129891870810, 3950507981111253018, 0, 4607276428163291266, 4039734467961182514, 3958670447477209202, 17, 21, 4607645906395371458, 4274009617547131058, 4517116740939905266, 17, 4607452607105497130, 4165834763588983982, 3724481880141683634, 1231, 3359690774181182250, 4608040575545056074, 4481200381954612154, 4607266673685076914, 4003775425162509106, 4120799329863519218, 3715475110299573074, 3562353362692373306, 17, 4607803553454570234, 4535130417396333370, 3994698235103722226, 3751503804155198670, 0, 3449763895952562290, 4300987938784671690, 3895645959803107490, 3760512209562613714, 17, 4246900926066735170, 3026425050194983674, 17, 2693158909840472714, 3913633703405804290, 3625429488407411402, 3377705717422054002, 3314655030916643450, 17, 3913634047053224626, 17, 3463274325090220626, 3206568846134934598, 4428173932871335294, 4562388319941164614, 0, 4607892196538931050, 4175326378469619794, 4148358123855279986, 3877983464871426114, 9, 4337640351767460426, 3941147491579198050, 3833114405009095154, 3643822243147938338, 9, 4175747950724512290, 9, 3896410716818635242, 4544471919197420114, 4085007790442019426, 4021975498576886274, 3778692900582324786, 21, 9, 9, 3913668513738259862, 4003706246097407398, 3305648656000928958, 3859969245877509470] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_11_10_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.l T4_10.l T5_11.l suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.l T4_10.l T5_11.l ([3118376341045516602] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_11_10_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.l T4_10.l T5_11.r suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.l T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_11_10_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.l T4_10.r T5_11.l suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.l T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_11_10_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.l T4_10.r T5_11.r suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.l T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_11_10_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.r T4_10.l T5_11.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.r T4_10.l T5_11.l ([3546604989117897578] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_11_10_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.r T4_10.l T5_11.r suffix592 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.r T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_11_10_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.r T4_10.r T5_11.l suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_5.r T3_11.r T4_10.r T5_11.l ([3608635258726542934] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_11_10_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.r T4_10.r T5_11.r suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_5.r T3_11.r T4_10.r T5_11.r ([3661432906047933998] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_11_10_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_11.v).add T4_10.v).add T5_11.v) T1_5 T2_5 T3_11 T4_10 T5_11 suffix211 = some suffix594 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_5 T3_11 T4_10 T5_11 suffix212 = some suffix594
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix213)
            · exact ok_root_11_10_11_b0
            · exact ok_root_11_10_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b2
            · exact ok_root_11_10_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b4
            · exact ok_root_11_10_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b6
            · exact ok_root_11_10_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b8
            · exact ok_root_11_10_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b10
            · exact ok_root_11_10_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b12
            · exact ok_root_11_10_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_11_10_11_b14
            · exact ok_root_11_10_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix590)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix341)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix275)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix265)
            · exact ok_root_11_10_11_b16
            · exact ok_root_11_10_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
            · exact ok_root_11_10_11_b18
            · exact ok_root_11_10_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix384)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix373)
            · exact ok_root_11_10_11_b20
            · exact ok_root_11_10_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix513)
            · exact ok_root_11_10_11_b22
            · exact ok_root_11_10_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
            · exact ok_root_11_10_11_b24
            · exact ok_root_11_10_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
            · exact ok_root_11_10_11_b26
            · exact ok_root_11_10_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
            · exact ok_root_11_10_11_b28
            · exact ok_root_11_10_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix593)
            · exact ok_root_11_10_11_b30
            · exact ok_root_11_10_11_b31

theorem ok_root_11_10 : run_root_11 T4_10 suffix203 = some suffix594 := by
  have h12 : allH [] run_root_11_10 suffix594 = some suffix594 := rfl
  have h11 := prepend (f := run_root_11_10) ok_root_11_10_11 h12
  have h10 := prepend (f := run_root_11_10) ok_root_11_10_10 h11
  have h9 := prepend (f := run_root_11_10) ok_root_11_10_9 h10
  have h8 := prepend (f := run_root_11_10) ok_root_11_10_8 h9
  have h7 := prepend (f := run_root_11_10) ok_root_11_10_7 h8
  have h6 := prepend (f := run_root_11_10) ok_root_11_10_6 h7
  have h5 := prepend (f := run_root_11_10) ok_root_11_10_5 h6
  have h4 := prepend (f := run_root_11_10) ok_root_11_10_4 h5
  have h3 := prepend (f := run_root_11_10) ok_root_11_10_3 h4
  have h2 := prepend (f := run_root_11_10) ok_root_11_10_2 h3
  have h1 := prepend (f := run_root_11_10) ok_root_11_10_1 h2
  have h0 := prepend (f := run_root_11_10) ok_root_11_10_0 h1
  exact h0

theorem ok_root_11_11 : run_root_11 T4_11 suffix594 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([0, 0, 1732042271897045738, 0, 0, 0, 1506150606452853386, 2224785917157620926, 9, 0, 9, 9, 9, 9, 9, 3607961670493665554, 9, 3071857548207323330, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2360799357906713090, 9, 0, 2648123247869606914, 3162017062985923578, 3305683212784630926, 2648571830868114114, 3422742185038986486] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix185 = some suffix629 := by
  have h12 : allH [] run_root_11 suffix629 = some suffix629 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_5.v).add T2_5.v) T1_5 T2_5 L3 L4 L5 suffix0 = some suffix629 := by
  have h12 : allH [] run_root suffix629 = some suffix629 := rfl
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


end MUB6Joint.Seed0Native.Slab05_05
