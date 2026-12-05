import MUB6Joint.FirstArithmetic.Parts.Slab09_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_11.v).add v.v) T1_9 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([873696300751719210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([8319453025000674, 0, 0, 485114647059828734, 0, 7231661640171022] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_11.v).add T3_2.v).add v.v) T1_9 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix7 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0, 606402358817070170, 7840603450727410, 0, 5, 0, 1597083947907422714, 8004116119353962, 2137173525319210634, 1227956573609231674, 258574347533491058, 6750235449059930, 240551152458557306, 5958784721709482, 0, 0, 7805211655621002, 8048172981765314, 7906426168366722, 6776674908055418] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_2.v).add T4_10.v).add v.v) T1_9 T2_11 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix28 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_2_10_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.l T4_10.l T5_5.l suffix30 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.l T4_10.l T5_5.l ([0, 1, 5, 2569042197894667982, 1, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_2_10_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.l T4_10.l T5_5.r suffix36 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.l T4_10.l T5_5.r ([0, 1, 1, 1579006958822759942, 214926213071323134, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1115047316656787454, 1, 1160497355981258750, 168510163219685374, 21, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_2_10_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.l T4_10.r T5_5.l suffix64 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.l T4_10.r T5_5.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_2_10_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.l T4_10.r T5_5.r suffix66 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.l T4_10.r T5_5.r ([0, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_2_10_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.r T4_10.l T5_5.l suffix75 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.r T4_10.l T5_5.l ([0, 5, 2973759886522850846, 5, 3598780444985793822, 5, 5, 2089731240113479534] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_10_5_b5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.l suffix84 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.l ([0, 5, 1381227481175956526, 5, 1462072221810826574, 5, 1867546275604339322, 5, 2047391116168272754, 5, 5, 5, 5, 5, 5, 5, 5, 682589186460491134, 5, 673221227275361958, 5, 1078704047080348674, 5, 1150295396782710038, 5, 5, 13, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_2_10_5_b5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.r suffix113 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.r ([0, 764669670035823958, 8522093159497382, 764519874436275958, 89392891352793086, 1345616936158894874, 378169883059297438, 2215, 2215, 5, 1133885567059107198, 440823676670058278, 1480751124272126794, 927274571432729662, 1588731876204354562, 999296826311974222, 7330622901198446, 21, 6987356372680614, 7189159539023510, 313426465091755246, 7409907729579190, 303926581716328054, 7040231430413814, 5, 448797640793005702, 21, 791168372971674734, 43927145298271638, 844982792814075182, 43720308305174174] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_2_10_5_b5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.l suffix144 = some suffix177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.l ([0, 2019779678063042030, 2235, 1, 1, 2640977853054721102, 2235, 3216343465763807030, 2235, 5, 1633314500352417182, 1, 1, 5, 2119589258472725566, 2632287175340727574, 2362458105251372582, 1, 717729204715855870, 1, 1, 1748354947029671398, 1163027724462202646, 1954570345826836334, 1477478712815017982, 1, 1, 1, 1, 5, 1389293799401856358, 1, 1397720447969140558] ++ tail) = some tail from by
      intro tail
      rfl) suffix177
  | decide +kernel

theorem ok_root_2_10_5_b5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.r suffix177 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.r ([0, 2235, 593254419883208702, 2495, 1052101942355726334, 2235, 2243, 2235, 2243, 1115818185690455822, 593734519581147134, 1, 1, 1705715403440790862, 990342184190353246, 1885648045572423678, 1390634063748677630, 312765465699713022, 6845716900245454, 1, 1, 2235, 2491, 2235, 2495, 1, 7409181871562750, 1, 1, 808619684164279950, 43385824867418110, 889156445604716542, 475203035078647806] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_2_10_5_b5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.l suffix210 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.l ([0, 2506970036875302914, 2965519042124716314, 2839814231052794042, 3474505119008757130, 5, 13, 2135986044498090722, 1784933980538321594, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_10_5_b5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.r suffix221 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.r ([0, 2165184682436777906, 1562406019391756234, 2227, 2239, 3002462786804372522, 2741768579456394062, 3416380535940846690, 2239, 1958168263904991602, 1490356963949681138, 2156177079412988426, 1679437710567152322, 13, 2606950861402208002, 1132782847619611066, 385581133603682834, 2227, 2239, 1578665598623409650, 2217305932685133586, 2239, 494248023522548618, 1290672467991337866, 566006481686633598, 1515940659012851954] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_2_10_5_b5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.l suffix247 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.l ([0, 3451195472771815970, 3388532105683302882, 4238063167898704866, 4535406295649918054, 3996245376386405882, 4607780283093632714, 5, 2695918524257278610, 3253502946767281050, 3181841193633848334, 9, 9, 2360361192062606330, 2000231551530761230, 2594081595640871974, 2323865549279366278, 2765720342554933378, 2963376807741991234, 1848397507881606146, 2009761971796188598, 2685060169138150074] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_2_10_5_b5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.r suffix269 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.r ([0, 2235, 2239, 2235, 2243, 4104753979338368146, 2239, 4608246089016034754, 2243, 2444227143870192394, 1949591994753973294, 3059522792284167410, 2243, 9, 2948784241742034842, 9, 2243, 2235, 2243, 2235, 2243, 2513685889089292250, 2243, 2810254360198351058, 2243, 1362290300327828662, 511549886932459070, 1415515596585443110, 2495, 2136610574963235242, 1080138229472328330, 2415064093645527730, 2243] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_10_5_b5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.l suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_10_5_b5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.r ([1052693560828108326] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_2_10_5_b5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.l suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.l ([2281401811938057886] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_2_10_5_b5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.r suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.r ([1462107216076644350] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_2_10_5_b5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.l suffix306 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_2_10_5_b5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.r suffix306 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.r ([1534438841853778898] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_2_10_5_b5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.l suffix307 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.l ([2749389861860416918] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_10_5_b5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.r suffix308 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.r ([1993242649326886598] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_10_5_b5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.l suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.l ([555059762446737006] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_2_10_5_b5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.r suffix310 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.l T5_5.r.r ([6275177681112270] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_2_10_5_b5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.l suffix311 = some suffix312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.l ([1198378947407659006] ++ tail) = some tail from by
      intro tail
      rfl) suffix312
  | decide +kernel

theorem ok_root_2_10_5_b5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.r suffix312 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.l T4_10.l.r T5_5.r.r ([158610018157531134] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_2_10_5_b5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.l suffix313 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.l ([1486944339615300210] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_10_5_b5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.r suffix314 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.l T5_5.r.r ([0, 321255306313669474, 6328401200745250, 347621595412003982, 5782966354709550, 13, 13, 752927969392388346, 13, 13, 6627571223919902, 21, 4863964224658718, 5417610985794614, 4556367299390162, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_2_10_5_b5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.l suffix330 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.l ([1900527450611420286] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_2_10_5_b5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.r suffix331 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.l T3_2.r.r T4_10.l.r T5_5.r.r ([0, 472886576012950982, 5013128128867718, 1179950858206989542, 508914329255251406, 1522225262934469114, 914239339169008122, 1891519710661233186, 1504210039737543210, 420088207426756182, 6117312097173046, 428202551939424254, 5391445633310630, 13, 735322588880583546, 1396326989409557582, 761416199057714390, 382814137007467846, 4828169942666542, 17, 400827912696991046, 1148426064701737674, 662037296540601058, 1148425562165906130, 5163117084876446, 5659580676677014, 121605642078863206, 5092121225883262, 13, 968282320091040902, 391821585160621318] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_10_5_b5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.l suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_10_5_b5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.r suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_10_5_b5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.l suffix362 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.l ([1298738013131513742] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_2_10_5_b5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.r suffix363 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.l T4_10.l.r T5_5.r.r ([339770187698700286] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_2_10_5_b5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.l suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_2_10_5_b5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.r suffix364 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.l T5_5.r.r ([492972633362160610] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_2_10_5_b5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.l suffix365 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.l ([1703389799882194518] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_2_10_5_b5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.r suffix366 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_11.l.r T3_2.r.r T4_10.l.r T5_5.r.r ([663370546994257622] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_2_10_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.r T4_10.l T5_5.r suffix83 = some suffix367 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_11.l T3_2.r T4_10.l T5_5.r suffix84 = some suffix367
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix309)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix210)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix144)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix113)
            · exact ok_root_2_10_5_b5_b0
            · exact ok_root_2_10_5_b5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix177)
            · exact ok_root_2_10_5_b5_b2
            · exact ok_root_2_10_5_b5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix247)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
            · exact ok_root_2_10_5_b5_b4
            · exact ok_root_2_10_5_b5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix269)
            · exact ok_root_2_10_5_b5_b6
            · exact ok_root_2_10_5_b5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix304)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
            · exact ok_root_2_10_5_b5_b8
            · exact ok_root_2_10_5_b5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix305)
            · exact ok_root_2_10_5_b5_b10
            · exact ok_root_2_10_5_b5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix307)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
            · exact ok_root_2_10_5_b5_b12
            · exact ok_root_2_10_5_b5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix308)
            · exact ok_root_2_10_5_b5_b14
            · exact ok_root_2_10_5_b5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix362)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix313)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix311)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix310)
            · exact ok_root_2_10_5_b5_b16
            · exact ok_root_2_10_5_b5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix312)
            · exact ok_root_2_10_5_b5_b18
            · exact ok_root_2_10_5_b5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix330)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix314)
            · exact ok_root_2_10_5_b5_b20
            · exact ok_root_2_10_5_b5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix331)
            · exact ok_root_2_10_5_b5_b22
            · exact ok_root_2_10_5_b5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix364)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix362)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix362)
            · exact ok_root_2_10_5_b5_b24
            · exact ok_root_2_10_5_b5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix363)
            · exact ok_root_2_10_5_b5_b26
            · exact ok_root_2_10_5_b5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix365)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix364)
            · exact ok_root_2_10_5_b5_b28
            · exact ok_root_2_10_5_b5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix366)
            · exact ok_root_2_10_5_b5_b30
            · exact ok_root_2_10_5_b5_b31

theorem ok_root_2_10_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.r T4_10.r T5_5.l suffix367 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.l T3_2.r T4_10.r T5_5.l ([3409232418237878246] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_2_10_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.r T4_10.r T5_5.r suffix368 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.l T3_2.r T4_10.r T5_5.r ([0, 0, 1, 1, 1, 3535332890148753286, 3234074821408772094, 1, 1, 1, 1, 2776129069719805950, 1, 1, 1, 17, 1, 17, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2503, 2495, 1, 1, 1, 1, 1, 1, 2335294665748762622, 2024259916148912126, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2505304607117823998, 3458772150915870510, 0, 2243, 2243, 4129806493958003902, 3698190288058055870, 4607620608911378274, 2243, 4562152848400808114, 4382536001579382914, 3307729764069199142, 2503, 3644786402184695206, 3190511576757824886, 9, 2243, 9, 3771239044062464450, 2296842839019129998, 2495, 2540036660484762662, 2269820150250339598, 2909332723089131874, 2243, 2873303049822149090, 1846967661545537534, 2495, 2305850123585744750, 1837932583525437438, 2837276352444623902, 2243, 2972383237611056034, 2774224527329741926, 3404728208206442182, 3125821217583423486, 2533110397012803582, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3117954645541797886, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1623182229809143758, 1150743601048182782, 1, 1, 2406457116086009062, 1938460986441137678, 2918605233775738742, 2414773305842421758, 9, 1200987073209704238, 1, 1, 9, 9, 9, 9, 3207590548569124758, 2694747161092222646, 1792492749335252990, 1085998967170347006, 1, 2287836240858107038, 1666339423377501590, 2152727616047082902, 1, 1, 1, 2044818585427967998, 1252694932088983550, 1801737613684723710] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_2_10_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.l T4_10.l T5_5.l suffix533 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.l T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_2_10_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.l T4_10.l T5_5.r suffix533 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.l T4_10.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_2_10_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.l T4_10.r T5_5.l suffix533 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.l T4_10.r T5_5.l ([2876122454307118902] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_2_10_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.l T4_10.r T5_5.r suffix534 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.l T4_10.r T5_5.r ([1768069862842896382] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_2_10_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.r T4_10.l T5_5.l suffix535 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.r T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_2_10_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.r T4_10.l T5_5.r suffix535 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.r T4_10.l T5_5.r ([1867352443004657414] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_2_10_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.r T4_10.r T5_5.l suffix536 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_11.r T3_2.r T4_10.r T5_5.l ([3091592355715948542] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_2_10_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.r T4_10.r T5_5.r suffix537 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_11.r T3_2.r T4_10.r T5_5.r ([0, 2452740778225819646, 1894443734574964734, 1, 1, 9, 9, 9, 9, 1, 1, 1280855657906233342, 1649640168318734334] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_2_10_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.l T4_10.l T5_5.l suffix550 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.l T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_2_10_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.l T4_10.l T5_5.r suffix550 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.l T4_10.l T5_5.r ([5975650521771230] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_10_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.l T4_10.r T5_5.l suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.l T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_10_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.l T4_10.r T5_5.r suffix551 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.l T4_10.r T5_5.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_2_10_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.r T4_10.l T5_5.l suffix552 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.r T4_10.l T5_5.l ([1450167531394411514] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_2_10_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.r T4_10.l T5_5.r suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.r T4_10.l T5_5.r ([4925363430542566] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_2_10_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.r T4_10.r T5_5.l suffix554 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.l T3_2.r T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_2_10_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.r T4_10.r T5_5.r suffix554 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.l T3_2.r T4_10.r T5_5.r ([815159450069347694] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.l T4_10.l T5_5.l suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.l T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.l T4_10.l T5_5.r suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.l T4_10.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.l T4_10.r T5_5.l suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.l T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.l T4_10.r T5_5.r suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.l T4_10.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.r T4_10.l T5_5.l suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.r T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.r T4_10.l T5_5.r suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.r T4_10.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.r T4_10.r T5_5.l suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_11.r T3_2.r T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_10_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.r T4_10.r T5_5.r suffix555 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.r T2_11.r T3_2.r T4_10.r T5_5.r ([5074930306420662] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_2_10_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_2.v).add T4_10.v).add T5_5.v) T1_9 T2_11 T3_2 T4_10 T5_5 suffix29 = some suffix556 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_11 T3_2 T4_10 T5_5 suffix30 = some suffix556
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix550)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix75)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix64)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix36)
            · exact ok_root_2_10_5_b0
            · exact ok_root_2_10_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix66)
            · exact ok_root_2_10_5_b2
            · exact ok_root_2_10_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix367)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
            · exact ok_root_2_10_5_b4
            · exact ok_root_2_10_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix368)
            · exact ok_root_2_10_5_b6
            · exact ok_root_2_10_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix535)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
            · exact ok_root_2_10_5_b8
            · exact ok_root_2_10_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
            · exact ok_root_2_10_5_b10
            · exact ok_root_2_10_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix536)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix535)
            · exact ok_root_2_10_5_b12
            · exact ok_root_2_10_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
            · exact ok_root_2_10_5_b14
            · exact ok_root_2_10_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix551)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix550)
            · exact ok_root_2_10_5_b16
            · exact ok_root_2_10_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix551)
            · exact ok_root_2_10_5_b18
            · exact ok_root_2_10_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix554)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix553)
            · exact ok_root_2_10_5_b20
            · exact ok_root_2_10_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix554)
            · exact ok_root_2_10_5_b22
            · exact ok_root_2_10_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
            · exact ok_root_2_10_5_b24
            · exact ok_root_2_10_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
            · exact ok_root_2_10_5_b26
            · exact ok_root_2_10_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
            · exact ok_root_2_10_5_b28
            · exact ok_root_2_10_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
            · exact ok_root_2_10_5_b30
            · exact ok_root_2_10_5_b31


end MUB6Joint.Seed0Native.Slab09_11
