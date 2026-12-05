import MUB6Joint.FirstArithmetic.Parts.Slab11_04.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix1616 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel

theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix1616 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_3 ([6749355123813210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_10_3_4 : run_root_10_3 T5_4 suffix1617 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_4 ([0, 21, 103653159692798906, 401216190339525410, 21, 49548116409183358, 21, 0, 21, 337778269583051770, 464072607899118386, 553950377085480166, 535935936070544598, 21, 21, 21, 21, 5738951622077526, 5941382414359530, 5602096591752558, 5791170010697022, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 140996972231728150, 6011389438635118, 0, 21, 5, 21, 6776323272719630, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_10_3_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_3.l T5_5.l suffix1663 = some suffix1664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_3.l T5_5.l ([1215980471252986306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1664
  | decide +kernel

theorem ok_root_10_3_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_3.l T5_5.r suffix1664 = some suffix1664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1664
  | decide +kernel

theorem ok_root_10_3_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_3.r T5_5.l suffix1664 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_3.r T5_5.l ([1495441366033057882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_10_3_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_3.r T5_5.r suffix1665 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_3.r T5_5.r ([2585840240888955750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_10_3_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_3.l T5_5.l suffix1666 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_3.l T5_5.l ([0, 17, 13, 17, 427850450556455130, 17, 13, 662037621486325142, 13, 5197905286228794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_10_3_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_3.l T5_5.r suffix1676 = some suffix1677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_3.l T5_5.r ([2467980719564449986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1677
  | decide +kernel

theorem ok_root_10_3_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_3.r T5_5.l suffix1677 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_3.r T5_5.l ([0, 1621304051026921810, 17, 1783433818394740778, 2720182583271597458, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 815897787413940810, 2206771848419231290, 17, 17, 17, 17, 17, 17, 536788925366995242, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 17, 13, 17, 17, 17, 17, 17, 13, 17, 13, 17, 17, 17, 17, 472886636177557426, 1693362108800435450, 662196270779033106, 1927725357618938606, 842181040723782026, 17, 950267475065677970, 2080671015287424522, 914943206600395386, 13, 1180981040413071626, 13, 644023335165586734, 2224786811922819554, 0, 5940712433319190, 1540767632986327290, 6380637712055258, 1586432550359316274, 5354874499329966, 1639317834882436118, 5807925189766798, 2739, 6019666767498002, 752505757384845162, 6336429463538202, 879213477721499066, 5522017463880998, 1031331868498774674, 5843135248395342, 1261016175645288758, 7181089705794854, 13, 259646491688180674, 1371746101006178450, 6696595828408094, 555204974096171006, 7039669548596798, 2739, 6960959861005154, 13, 7216119824390810, 637483646575884122, 6538197590322430, 5642254171016374, 6802114992041046, 2747, 0, 13, 13, 13, 13, 17, 17, 2739, 4607217419657159222, 13, 13, 13, 13, 17, 13, 2747, 17, 13, 13, 13, 3099558459462994074, 13, 2739, 13, 13, 13, 13, 2333656252491671330, 13, 2747, 13, 5611863398000794, 13, 249074567347660578, 13, 5259538435730058, 1130623406843848642, 0, 21, 5013764246365658, 6406660651804922, 293842197598176362, 21, 373806383510776146, 5966280467155682, 247943247906228218, 21, 21, 21, 23947019653620646, 21, 21, 21, 5197352808466122, 21, 13, 21, 24932525013931538, 21, 5870489035696706, 21, 6213605781031186, 21, 13, 21, 6935297775895906, 21, 21, 21, 6354094178453474, 0, 13, 13, 13, 13, 17, 13, 2143721633426097006, 17, 13, 13, 17, 13, 1513217840704180646, 17, 13, 13, 13, 1585970754081146274, 13, 2747, 13, 13, 13, 13, 13, 13, 960493774443152022, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_10_3_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_3.r T5_5.r suffix1888 = some suffix1894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_3.r T5_5.r ([0, 17, 13, 13, 3670741556570252482, 2747855477267939966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1894
  | decide +kernel

theorem ok_root_10_3_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_3.l T5_5.l suffix1894 = some suffix1895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_3.l T5_5.l ([5286331016292106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1895
  | decide +kernel

theorem ok_root_10_3_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_3.l T5_5.r suffix1895 = some suffix1895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1895
  | decide +kernel

theorem ok_root_10_3_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_3.r T5_5.l suffix1895 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_3.r T5_5.l ([392921474528249194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_10_3_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_3.r T5_5.r suffix1896 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_10_3_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_3.l T5_5.l suffix1896 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_3.l T5_5.l ([5092558928152762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_10_3_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_3.l T5_5.r suffix1897 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_10_3_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_3.r T5_5.l suffix1897 = some suffix1907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_3.r T5_5.l ([0, 21, 5004332330919650, 21, 6389948414477778, 13, 21, 185474415959627138, 6081629758261210, 482958282339459982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1907
  | decide +kernel

theorem ok_root_10_3_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_3.r T5_5.r suffix1907 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_3.r T5_5.r ([1477901955948724838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_10_3_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_3.l T5_5.l suffix1908 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_10_3_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_3.l T5_5.r suffix1908 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_10_3_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_3.r T5_5.l suffix1908 = some suffix1909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_3.r T5_5.l ([1352641193355811002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1909
  | decide +kernel

theorem ok_root_10_3_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_3.r T5_5.r suffix1909 = some suffix1909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1909
  | decide +kernel

theorem ok_root_10_3_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_3.l T5_5.l suffix1909 = some suffix1910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_3.l T5_5.l ([491965480292797646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1910
  | decide +kernel

theorem ok_root_10_3_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_3.l T5_5.r suffix1910 = some suffix1910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1910
  | decide +kernel

theorem ok_root_10_3_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_3.r T5_5.l suffix1910 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_3.r T5_5.l ([0, 13, 934466134818855426, 13, 168194490401664542, 1856973980760148690, 0, 269084741716679870, 13, 5, 13, 7602842022321902, 791212636065767006, 16873932984426038, 1115603321772579826, 7620765239810994, 13, 7840736527776530, 13, 7259665806167294, 7243245407608070, 7470789461531766, 7639095891319746, 1291687746401737618, 13, 21, 13, 7976727699913902, 458601315560332178, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15863752550225994, 13, 6380893646007034, 13, 0, 21, 13, 21, 13, 21, 6978907837729490, 21, 7269222225816034, 21, 13, 21, 13, 21, 21, 21, 21, 13, 13, 13, 21, 13, 21, 8003798610492050, 13, 21, 13, 21, 13, 21, 21, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 376872889405676934, 13, 21, 7374903528532730, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_10_3_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_3.r T5_5.r suffix2012 = some suffix2015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_3.r T5_5.r ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2015
  | decide +kernel

theorem ok_root_10_3_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_3.l T5_5.l suffix2015 = some suffix2015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2015
  | decide +kernel

theorem ok_root_10_3_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_3.l T5_5.r suffix2015 = some suffix2015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2015
  | decide +kernel

theorem ok_root_10_3_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_3.r T5_5.l suffix2015 = some suffix2016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_3.r T5_5.l ([177588719062730194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2016
  | decide +kernel

theorem ok_root_10_3_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_3.r T5_5.r suffix2016 = some suffix2016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2016
  | decide +kernel

theorem ok_root_10_3_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_3.l T5_5.l suffix2016 = some suffix2017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_3.l T5_5.l ([6336775742523746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2017
  | decide +kernel

theorem ok_root_10_3_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_3.l T5_5.r suffix2017 = some suffix2017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2017
  | decide +kernel

theorem ok_root_10_3_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_3.r T5_5.l suffix2017 = some suffix2032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_3.r T5_5.l ([0, 13, 21, 13, 21, 13, 21, 168827809603921122, 21, 6988047672083430, 21, 21, 13, 21, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2032
  | decide +kernel

theorem ok_root_10_3_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_3.r T5_5.r suffix2032 = some suffix2034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_3.r T5_5.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2034
  | decide +kernel

theorem ok_root_10_3_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add T4_3.v).add T5_5.v) T1_11 T2_4 T3_10 T4_3 T5_5 suffix1662 = some suffix2034 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_10 T4_3 T5_5 suffix1663 = some suffix2034
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1908)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1894)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1666)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1664)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1664)
            · exact ok_root_10_3_5_b0
            · exact ok_root_10_3_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1665)
            · exact ok_root_10_3_5_b2
            · exact ok_root_10_3_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1677)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1676)
            · exact ok_root_10_3_5_b4
            · exact ok_root_10_3_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1888)
            · exact ok_root_10_3_5_b6
            · exact ok_root_10_3_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1896)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1895)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1895)
            · exact ok_root_10_3_5_b8
            · exact ok_root_10_3_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1896)
            · exact ok_root_10_3_5_b10
            · exact ok_root_10_3_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1897)
            · exact ok_root_10_3_5_b12
            · exact ok_root_10_3_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1907)
            · exact ok_root_10_3_5_b14
            · exact ok_root_10_3_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2015)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1909)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1908)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1908)
            · exact ok_root_10_3_5_b16
            · exact ok_root_10_3_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1909)
            · exact ok_root_10_3_5_b18
            · exact ok_root_10_3_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1910)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1910)
            · exact ok_root_10_3_5_b20
            · exact ok_root_10_3_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2012)
            · exact ok_root_10_3_5_b22
            · exact ok_root_10_3_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2016)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2015)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2015)
            · exact ok_root_10_3_5_b24
            · exact ok_root_10_3_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2016)
            · exact ok_root_10_3_5_b26
            · exact ok_root_10_3_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2017)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2017)
            · exact ok_root_10_3_5_b28
            · exact ok_root_10_3_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2032)
            · exact ok_root_10_3_5_b30
            · exact ok_root_10_3_5_b31

theorem ok_root_10_3_6 : run_root_10_3 T5_6 suffix2034 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_3_7 : run_root_10_3 T5_7 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_3_8 : run_root_10_3 T5_8 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_3_9 : run_root_10_3 T5_9 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_3_10 : run_root_10_3 T5_10 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_3_11 : run_root_10_3 T5_11 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix1616 = some suffix2035 := by
  have h12 : allH [] run_root_10_3 suffix2035 = some suffix2035 := rfl
  have h11 := prepend (f := run_root_10_3) ok_root_10_3_11 h12
  have h10 := prepend (f := run_root_10_3) ok_root_10_3_10 h11
  have h9 := prepend (f := run_root_10_3) ok_root_10_3_9 h10
  have h8 := prepend (f := run_root_10_3) ok_root_10_3_8 h9
  have h7 := prepend (f := run_root_10_3) ok_root_10_3_7 h8
  have h6 := prepend (f := run_root_10_3) ok_root_10_3_6 h7
  have h5 := prepend (f := run_root_10_3) ok_root_10_3_5 h6
  have h4 := prepend (f := run_root_10_3) ok_root_10_3_4 h5
  have h3 := prepend (f := run_root_10_3) ok_root_10_3_3 h4
  have h2 := prepend (f := run_root_10_3) ok_root_10_3_2 h3
  have h1 := prepend (f := run_root_10_3) ok_root_10_3_1 h2
  have h0 := prepend (f := run_root_10_3) ok_root_10_3_0 h1
  exact h0

noncomputable def run_root_10_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add T4_4.v).add v.v) T1_11 T2_4 T3_10 T4_4 v

theorem ok_root_10_4_0 : run_root_10_4 T5_0 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_4_1 : run_root_10_4 T5_1 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_4_2 : run_root_10_4 T5_2 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_4_3 : run_root_10_4 T5_3 suffix2035 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_10_4_4 : run_root_10_4 T5_4 suffix2035 = some suffix2046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_4 ([0, 0, 869615527500417994, 357617891878640330, 6063815037295886, 574018509323901858, 6353892339632786, 0, 21, 6477797615074510, 336831255407163014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2046
  | decide +kernel

theorem ok_root_10_4_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_4.l T5_5.l suffix2047 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_4.l T5_5.l ([2234876130002359418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_10_4_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_4.l T5_5.r suffix2048 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_10_4_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_4.r T5_5.l suffix2048 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_10_4_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_4.r T5_5.r suffix2048 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_10_4_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_4.l T5_5.l suffix2048 = some suffix2226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_4.l T5_5.l ([0, 2098686093561730618, 3161535699431473862, 0, 17, 17, 17, 17, 9, 17, 987540451681659106, 2215981796478346266, 2261721523143103182, 906004268549000034, 2206771053967968194, 1032558263064078842, 2207008875357922818, 9, 1711780725014692742, 9, 671852358197561914, 17, 1774768821297481034, 0, 17, 17, 17, 17, 17, 17, 17, 3634413694330101822, 17, 3423509591614742534, 3788547142040043526, 17, 17, 3562355301520769566, 4301077761384357894, 3044626629363195910, 17, 2946215777396441094, 17, 17, 3062455700168270222, 17, 2666270518592616162, 3706470361032213334, 1121404338667865874, 2368901520661251062, 2882312127851339846, 1559692427806201666, 2703571548036068310, 0, 313056455315954210, 1677076289229534594, 736693835702212762, 1839689471935648882, 159405430559907062, 2739, 403013381428468546, 1577715004495517466, 60696443463891194, 1068914418069034034, 9, 1272042594272490230, 6159915090758498, 2739, 213668691623008786, 1140742480590882314, 5, 1579131311514195802, 5, 7382820557192534, 2739, 439895527673305986, 1488988512395991170, 7480148878432706, 799956281057154554, 178819339447703738, 1115401580066116874, 7057287815166882, 2739, 7321325433993930, 538571186175481682, 0, 3135961092410290726, 13, 3091329716675334446, 13, 2739, 4607595763787169918, 3509218902205657486, 4274944955108728838, 2658456386967912710, 13, 2676866609855995942, 13, 2739, 3941036459362328582, 2855941870022336582, 3671436002366398470, 13, 13, 13, 13, 2739, 13, 2965844653099750366, 4032837124126314782, 13, 13, 13, 13, 2739, 13, 2371061639526683294, 3582248463398993926, 2010130679483865058, 3734434068411019790, 609731973695440202, 1893249070744920510, 0, 6644309991614474, 636630246230434646, 898226078480368198, 6195090747517466, 581869310127916682, 834541557546353986, 357600394401817262, 21, 329918338042234282, 573473439338161298, 7295263371540690, 259436365186954442, 7515333385041906, 529898633525801902, 6916498770922106, 6574409180694450, 7127742609881538, 51980065034663450, 21, 7216987802567686, 106569064872948366, 21, 6609318608299714, 21, 6882221123495274, 0, 2199124375269900294, 13, 2280602387382607878, 2170743738629455990, 3342277371073609734, 2252600008520032262, 3207670613710036998, 1830075221619638278, 1612728161633419270, 2874193083546542086, 1829560461635723270, 1, 13, 13, 13, 13, 1739664888375665602, 13, 1821481747906527582, 3046284648844673030, 13, 13, 13, 1114038374552887614, 13, 1308080186823696406, 2650038035858661382, 762748275795121594, 2343248342644277254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2226
  | decide +kernel

theorem ok_root_10_4_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_4.l T5_5.r suffix2226 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_4.l T5_5.r ([0, 3805549646280049542, 4418127345938726918, 4031398963219964430, 4221231484521144326, 3045506409361104902, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_10_4_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_4.r T5_5.l suffix2233 = some suffix2234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_10.r T4_4.r T5_5.l ([4546131155144937614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2234
  | decide +kernel

theorem ok_root_10_4_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_4.r T5_5.r suffix2234 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_10.r T4_4.r T5_5.r ([3673039902386798598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_10_4_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_4.l T5_5.l suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_10_4_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_4.l T5_5.r suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_10_4_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_4.r T5_5.l suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_10_4_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_4.r T5_5.r suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_10_4_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_4.l T5_5.l suffix2235 = some suffix2240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_4.l T5_5.l ([0, 6231283950806650, 879613699460423942, 6521770313802762, 1614262881826742278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2240
  | decide +kernel

theorem ok_root_10_4_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_4.l T5_5.r suffix2240 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_4.l T5_5.r ([2226655484413755398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_4_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_4.r T5_5.l suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_10.r T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_4_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_4.r T5_5.r suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_10.r T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_4_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_4.l T5_5.l suffix2241 = some suffix2242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_4.l T5_5.l ([2092093326130943402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2242
  | decide +kernel

theorem ok_root_10_4_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_4.l T5_5.r suffix2242 = some suffix2242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2242
  | decide +kernel

theorem ok_root_10_4_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_4.r T5_5.l suffix2242 = some suffix2242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2242
  | decide +kernel

theorem ok_root_10_4_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_4.r T5_5.r suffix2242 = some suffix2242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2242
  | decide +kernel

theorem ok_root_10_4_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_4.l T5_5.l suffix2242 = some suffix2350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_4.l T5_5.l ([0, 5, 13, 0, 5, 5, 1345365853218019930, 5, 5, 13, 5, 7690760720137186, 458165909811370482, 7915181560650554, 845536870161979530, 5, 5, 5, 791832272004192826, 5, 0, 13, 13, 2579247352984377130, 13, 2534290238558180922, 13, 13, 13, 13, 13, 2002584505768359370, 13, 2047893181336425610, 13, 13, 13, 5, 13, 13, 13, 13, 13, 1750065186095503602, 2893900901573989706, 358489168240187050, 13, 0, 7770299311888746, 13, 5, 548532975642350970, 7435596772350666, 7568401397020874, 7620417972525626, 7889656687490962, 21, 13, 8136351094715458, 21, 7357037550954442, 21, 7603500205561530, 13, 21, 8258971534219698, 8003142239525538, 323554831602030746, 13, 21, 7898065609193634, 21, 8126901705455554, 0, 13, 13, 13, 1425939035998540938, 13, 1534289310181282654, 13, 13, 13, 13, 889957904219980622, 13, 1061340980932768294, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16496908939826978, 1894330989976121814, 5, 2191955428621949114, 7744468669725234, 1219345198514665082, 494471732304812210, 1670202141018444806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2350
  | decide +kernel

theorem ok_root_10_4_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_4.l T5_5.r suffix2350 = some suffix2357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_4.l T5_5.r ([0, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2357
  | decide +kernel

theorem ok_root_10_4_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_4.r T5_5.l suffix2357 = some suffix2358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_10.r T4_4.r T5_5.l ([3209811290218304658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2358
  | decide +kernel

theorem ok_root_10_4_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_4.r T5_5.r suffix2358 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_10.r T4_4.r T5_5.r ([3502892882725019654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_10_4_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_4.l T5_5.l suffix2359 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_10_4_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_4.l T5_5.r suffix2359 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_10_4_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_4.r T5_5.l suffix2359 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_10_4_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_4.r T5_5.r suffix2359 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_10_4_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_4.l T5_5.l suffix2359 = some suffix2374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_4.l T5_5.l ([0, 13, 6970017834608538, 538483619247669902, 7357200944424418, 1115392817977950214, 21, 7340209597833438, 7506544779782290, 386298015177458746, 7933293073725242, 846166554882003318, 21, 7960196188013270, 431747205156241414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2374
  | decide +kernel

theorem ok_root_10_4_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_4.l T5_5.r suffix2374 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_4.l T5_5.r ([2222843073109266578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_10_4_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_4.r T5_5.l suffix2375 = some suffix2376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_10.r T4_4.r T5_5.l ([2102704416474038278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2376
  | decide +kernel

theorem ok_root_10_4_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_4.r T5_5.r suffix2376 = some suffix2377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_10.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_10.r T4_4.r T5_5.r ([2795853888914186246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2377
  | decide +kernel

theorem ok_root_10_4_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add T4_4.v).add T5_5.v) T1_11 T2_4 T3_10 T4_4 T5_5 suffix2046 = some suffix2377 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_10 T4_4 T5_5 suffix2047 = some suffix2377
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2241)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2048)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2048)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2048)
            · exact ok_root_10_4_5_b0
            · exact ok_root_10_4_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2048)
            · exact ok_root_10_4_5_b2
            · exact ok_root_10_4_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2233)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2226)
            · exact ok_root_10_4_5_b4
            · exact ok_root_10_4_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2234)
            · exact ok_root_10_4_5_b6
            · exact ok_root_10_4_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
            · exact ok_root_10_4_5_b8
            · exact ok_root_10_4_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
            · exact ok_root_10_4_5_b10
            · exact ok_root_10_4_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2241)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2240)
            · exact ok_root_10_4_5_b12
            · exact ok_root_10_4_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2241)
            · exact ok_root_10_4_5_b14
            · exact ok_root_10_4_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2359)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2242)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2242)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2242)
            · exact ok_root_10_4_5_b16
            · exact ok_root_10_4_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2242)
            · exact ok_root_10_4_5_b18
            · exact ok_root_10_4_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2357)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2350)
            · exact ok_root_10_4_5_b20
            · exact ok_root_10_4_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2358)
            · exact ok_root_10_4_5_b22
            · exact ok_root_10_4_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2359)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2359)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2359)
            · exact ok_root_10_4_5_b24
            · exact ok_root_10_4_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2359)
            · exact ok_root_10_4_5_b26
            · exact ok_root_10_4_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2375)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2374)
            · exact ok_root_10_4_5_b28
            · exact ok_root_10_4_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2376)
            · exact ok_root_10_4_5_b30
            · exact ok_root_10_4_5_b31


end MUB6Joint.Seed0Native.Slab11_04
