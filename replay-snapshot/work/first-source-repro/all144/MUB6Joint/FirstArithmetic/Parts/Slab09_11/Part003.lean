import MUB6Joint.FirstArithmetic.Parts.Slab09_11.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_3_10_6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_3.l T4_10.r T5_6.l suffix1553 = some suffix1843 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_11.l T3_3.l T4_10.r T5_6.l suffix1554 = some suffix1843
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1757)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1625)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1621)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1619)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1586)
            · exact ok_root_3_10_6_b2_b0
            · exact ok_root_3_10_6_b2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1620)
            · exact ok_root_3_10_6_b2_b2
            · exact ok_root_3_10_6_b2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1623)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1622)
            · exact ok_root_3_10_6_b2_b4
            · exact ok_root_3_10_6_b2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1624)
            · exact ok_root_3_10_6_b2_b6
            · exact ok_root_3_10_6_b2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1753)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1689)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1656)
            · exact ok_root_3_10_6_b2_b8
            · exact ok_root_3_10_6_b2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1720)
            · exact ok_root_3_10_6_b2_b10
            · exact ok_root_3_10_6_b2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1755)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1754)
            · exact ok_root_3_10_6_b2_b12
            · exact ok_root_3_10_6_b2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1756)
            · exact ok_root_3_10_6_b2_b14
            · exact ok_root_3_10_6_b2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1811)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1808)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1806)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1774)
            · exact ok_root_3_10_6_b2_b16
            · exact ok_root_3_10_6_b2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1807)
            · exact ok_root_3_10_6_b2_b18
            · exact ok_root_3_10_6_b2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1810)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1809)
            · exact ok_root_3_10_6_b2_b20
            · exact ok_root_3_10_6_b2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1810)
            · exact ok_root_3_10_6_b2_b22
            · exact ok_root_3_10_6_b2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1839)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1837)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1836)
            · exact ok_root_3_10_6_b2_b24
            · exact ok_root_3_10_6_b2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1838)
            · exact ok_root_3_10_6_b2_b26
            · exact ok_root_3_10_6_b2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1841)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1840)
            · exact ok_root_3_10_6_b2_b28
            · exact ok_root_3_10_6_b2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1842)
            · exact ok_root_3_10_6_b2_b30
            · exact ok_root_3_10_6_b2_b31

theorem ok_root_3_10_6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_3.l T4_10.r T5_6.r suffix1843 = some suffix1876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_3.l T4_10.r T5_6.r ([0, 1785890308702075098, 5, 5, 5, 2299151510564501090, 5, 5, 5, 1615008987222710786, 1308948681407207954, 1975050383339829986, 1696064486206364362, 2137277250934511546, 1894267314132219986, 2362228293366216946, 2128269579233433906, 753730881696299378, 5, 5, 5, 1487624433236440762, 5, 5, 5, 6476905968532306, 21, 627577400711969934, 502012838030605186, 960994028348766218, 781306941942003858, 1388413428204304802, 1150311573944793498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1876
  | decide +kernel

theorem ok_root_3_10_6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_3.r T4_10.l T5_6.l suffix1876 = some suffix1877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_3.r T4_10.l T5_6.l ([2253641706744312470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1877
  | decide +kernel

theorem ok_root_3_10_6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_3.r T4_10.l T5_6.r suffix1877 = some suffix1890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_3.r T4_10.l T5_6.r ([0, 1, 9, 2596583038338986542, 5, 5, 9, 9, 1929311852064404030, 5, 5, 1515218674305200854, 1209307631345202466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1890
  | decide +kernel

theorem ok_root_3_10_6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_3.r T4_10.r T5_6.l suffix1890 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_3.r T4_10.r T5_6.l ([4206467601639437258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_3_10_6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_3.r T4_10.r T5_6.r suffix1891 = some suffix1915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_3.r T4_10.r T5_6.r ([0, 2713395007552746422, 5, 5, 5, 5, 5, 9, 2317526694656480890, 2704387782125213330, 2461457001570031490, 9, 9, 2100026262205494230, 5, 5, 5, 5, 1775996194959389842, 1479224327042758178, 2027753335120983642, 1722093062466828106, 2091634849067561846, 2226382077840848010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1915
  | decide +kernel

theorem ok_root_3_10_6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.l T4_10.l T5_6.l suffix1915 = some suffix1916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.l T4_10.l T5_6.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1916
  | decide +kernel

theorem ok_root_3_10_6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.l T4_10.l T5_6.r suffix1916 = some suffix1917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.l T4_10.l T5_6.r ([8980644270716594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1917
  | decide +kernel

theorem ok_root_3_10_6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.l T4_10.r T5_6.l suffix1917 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.l T4_10.r T5_6.l ([0, 9, 9, 9, 2173244406581963634, 9, 9, 9, 9, 9, 9, 843778413442084574, 6574663214517830, 1343030917641785342, 699618248033992462, 924913575186668114, 2045056378873859214, 1478354342023338922, 1398125126026514310, 772397190418411286, 1434136305090415742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_3_10_6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.l T4_10.r T5_6.r suffix1938 = some suffix1959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.l T4_10.r T5_6.r ([0, 1543127564152765146, 1885180967219469106, 1606098347422571258, 9, 9, 2254361959253277082, 2038338521742539170, 9, 9, 9, 6925747129359438, 60599308495142486, 6916323728612510, 267888899944880698, 79080114926647842, 970027662413962034, 664231037710105298, 97103300694982310, 907513923793632278, 376343983879191522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1959
  | decide +kernel

theorem ok_root_3_10_6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.r T4_10.l T5_6.l suffix1959 = some suffix1959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.r T4_10.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1959
  | decide +kernel

theorem ok_root_3_10_6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.r T4_10.l T5_6.r suffix1959 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.r T4_10.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_3_10_6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.r T4_10.r T5_6.l suffix1960 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_3.r T4_10.r T5_6.l ([0, 9, 2162396259791099786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_3_10_6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.r T4_10.r T5_6.r suffix1963 = some suffix1980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_3.r T4_10.r T5_6.r ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1235899211925419458, 997629862657128242, 1667778102203250586, 1362095689252730930, 2001448687280059666, 1533277043774658874, 1105742581653387618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1980
  | decide +kernel

theorem ok_root_3_10_6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.l T4_10.l T5_6.l suffix1980 = some suffix1988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.l T4_10.l T5_6.l ([0, 5101595258636202, 5888158012127170, 454871953349454186, 5250449849817362, 391821798858962354, 5119255786097402, 5888192094661146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1988
  | decide +kernel

theorem ok_root_3_10_6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.l T4_10.l T5_6.r suffix1988 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.l T4_10.l T5_6.r ([6002299880741482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_3_10_6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.l T4_10.r T5_6.l suffix1989 = some suffix2000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.l T4_10.r T5_6.l ([0, 1206972463786560114, 256712993909824210, 1103389195414813586, 1188958228335523818, 472886385756916838, 5241687721933754, 1224986870483168374, 274727409095622006, 409836179751852362, 1197965418622564954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2000
  | decide +kernel

theorem ok_root_3_10_6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.l T4_10.r T5_6.r suffix2000 = some suffix2011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.l T4_10.r T5_6.r ([0, 5408165059099202, 554390287749740522, 5, 5, 21, 5390606846712934, 5329734308985122, 21, 274824286168939210, 122642560974846546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2011
  | decide +kernel

theorem ok_root_3_10_6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.r T4_10.l T5_6.l suffix2011 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.r T4_10.l T5_6.l ([977298674277152450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_3_10_6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.r T4_10.l T5_6.r suffix2012 = some suffix2013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.r T4_10.l T5_6.r ([618140305903843282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2013
  | decide +kernel

theorem ok_root_3_10_6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.r T4_10.r T5_6.l suffix2013 = some suffix2014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_3.r T4_10.r T5_6.l ([1495203139152468514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2014
  | decide +kernel

theorem ok_root_3_10_6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.r T4_10.r T5_6.r suffix2014 = some suffix2015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_3.r T4_10.r T5_6.r ([1023019914576788058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2015
  | decide +kernel

theorem ok_root_3_10_6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.l T4_10.l T5_6.l suffix2015 = some suffix2016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.l T4_10.l T5_6.l ([5897176101264370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2016
  | decide +kernel

theorem ok_root_3_10_6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.l T4_10.l T5_6.r suffix2016 = some suffix2016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.l T4_10.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2016
  | decide +kernel

theorem ok_root_3_10_6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.l T4_10.r T5_6.l suffix2016 = some suffix2017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.l T4_10.r T5_6.l ([86227606487170390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2017
  | decide +kernel

theorem ok_root_3_10_6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.l T4_10.r T5_6.r suffix2017 = some suffix2018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.l.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.l T4_10.r T5_6.r ([78007142296058850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2018
  | decide +kernel

theorem ok_root_3_10_6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.r T4_10.l T5_6.l suffix2018 = some suffix2018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.r T4_10.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2018
  | decide +kernel

theorem ok_root_3_10_6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.r T4_10.l T5_6.r suffix2018 = some suffix2018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.r T4_10.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2018
  | decide +kernel

theorem ok_root_3_10_6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.r T4_10.r T5_6.l suffix2018 = some suffix2019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_3.r T4_10.r T5_6.l ([1022650916496472842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2019
  | decide +kernel

theorem ok_root_3_10_6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.r T4_10.r T5_6.r suffix2019 = some suffix2023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_3.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_3.r T4_10.r T5_6.r ([0, 418896335266068674, 194674414963390714, 1050147384094356914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2023
  | decide +kernel

theorem ok_root_3_10_6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_3.v).add T4_10.v).add T5_6.v) T1_9 T2_11 T3_3 T4_10 T5_6 suffix1303 = some suffix2023 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_11 T3_3 T4_10 T5_6 suffix1304 = some suffix2023
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1915)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1876)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1553)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1531)
            · exact ok_root_3_10_6_b0
            · exact ok_root_3_10_6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1843)
            · exact ok_root_3_10_6_b2
            · exact ok_root_3_10_6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1890)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1877)
            · exact ok_root_3_10_6_b4
            · exact ok_root_3_10_6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1891)
            · exact ok_root_3_10_6_b6
            · exact ok_root_3_10_6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1959)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1917)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1916)
            · exact ok_root_3_10_6_b8
            · exact ok_root_3_10_6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1938)
            · exact ok_root_3_10_6_b10
            · exact ok_root_3_10_6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1960)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1959)
            · exact ok_root_3_10_6_b12
            · exact ok_root_3_10_6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1963)
            · exact ok_root_3_10_6_b14
            · exact ok_root_3_10_6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2015)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2011)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1989)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1988)
            · exact ok_root_3_10_6_b16
            · exact ok_root_3_10_6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2000)
            · exact ok_root_3_10_6_b18
            · exact ok_root_3_10_6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2013)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2012)
            · exact ok_root_3_10_6_b20
            · exact ok_root_3_10_6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2014)
            · exact ok_root_3_10_6_b22
            · exact ok_root_3_10_6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2018)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2016)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2016)
            · exact ok_root_3_10_6_b24
            · exact ok_root_3_10_6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2017)
            · exact ok_root_3_10_6_b26
            · exact ok_root_3_10_6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2018)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2018)
            · exact ok_root_3_10_6_b28
            · exact ok_root_3_10_6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2019)
            · exact ok_root_3_10_6_b30
            · exact ok_root_3_10_6_b31

theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix2023 = some suffix2087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_7 ([0, 799822442817124338, 1182408551365081274, 1614912531132839546, 1227857783622203330, 0, 5, 5, 5, 5, 5, 5, 5, 2128489627587958682, 5, 5, 5, 9, 5, 2569666486389634770, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 5, 5, 5, 5, 1506948984696993698, 1182364682359404874, 1515789530378680538, 0, 9, 2191504837998762146, 2038479053072693506, 9, 9, 9, 9, 9, 9, 9, 799708522693523538, 1141744376507005146, 952804032202668378, 1479646633502176802, 1209606277013960642, 1695555361076934330, 1452598183594031122, 709671791517137346, 1362553163206244210, 1052006781229717658, 1434856309231974434, 24350661852264938, 141365340712990962, 726542887726086570, 5, 492619624026733130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2087
  | decide +kernel

theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix2087 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_8 ([7869244912897650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_3_10_9 : run_root_3_10 T5_9 suffix2088 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix2088 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix2088 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix1261 = some suffix2088 := by
  have h12 : allH [] run_root_3_10 suffix2088 = some suffix2088 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

theorem ok_root_3_11 : run_root_3 T4_11 suffix2088 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 2621102576849231126, 3674945572610743614, 1549246265977764834, 0, 0, 5, 2829784540651756654, 2541967331764206598, 3090721018112834178, 2811998935050443314, 2188756626745507382, 1549394754947514310, 2206771231120522194, 0, 5, 2272085390908668866, 5, 2569173741971388954, 5, 5, 1190131108948213222, 5, 1793301644390169426, 5, 0, 0, 2839240478090164250, 5, 5, 2893512372037383770, 2297458890226268226, 5, 5, 0, 9, 2389214638038199242, 9, 2578198490461981742, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1874085606404886486, 1352279008728186670, 2288055685666324478, 1838337511269089182, 2404947889222761830, 1928339959706016926, 2306246109082279326, 1794045540768845510, 1316980416278507134, 1, 1, 1821102365855313038, 2118040547681746126, 0, 2155220799662979986, 1921209377691663194, 2380259845974653954, 5, 2434338621012187706, 2245363186724559410, 2605325692882246370, 5, 9, 9, 9, 2065315821213875090, 9, 9, 9, 2335452771457792682, 825867716483931806, 511064051522993510, 1, 1478582151384194086, 1123298814644452266, 1901572718495333678, 5, 790331732601904694, 21, 1, 1, 1389082016551795774, 943515692584033282, 1758112993967987854, 1362112679950072926, 2271409036638518186, 0, 5, 9, 5, 1, 2064084832047537430, 5, 4044439169771157186, 0, 9, 2497494560321911010, 2803352341249743242, 2641460060197517730, 9, 9, 2866517111012276186, 9, 9, 9, 9, 9, 9, 9, 2027647875739023674, 1686011557072337234, 2342450922510088906, 5, 2190212663189960258, 2396925066928453530, 1866199990615276026, 1479241970029861362, 2145097424307739330, 1794203415178074786, 1956368800316028658, 2558852974214272970, 2181135154875987954, 2406350174570346986, 0, 5, 9, 2677541608004639258, 5, 2866552252434495650, 2396942512565091234, 5, 2414886688519092490, 1423145235952041102, 617344121387875742, 1306051893989948566, 689401921508736238, 465123178897734602, 1333073371805179102, 689744702680857918, 1396194409967516426, 1095341313693317874, 1324338979788553230, 0, 1222323045633358954, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 2065368580592466482, 5, 1957370313674398274, 2155440581729614482, 925509583739288346, 5, 511424991800064954, 925553572450401326, 1154751360055377362, 0, 2344521534774090026, 5, 5, 5, 2578664880961173458, 2434663861705988226, 5, 5, 2245548024937060682, 2074507850091501938, 2398573517805443506, 2227568510152096202, 9, 2335681538596124802, 2596679262290630762, 2443688635966814418, 1425224656243128730, 5, 5, 5, 1893423319043012482, 5, 5, 5, 1105733205740149282, 853751262846384690, 1425242248160680634, 5, 1605457083036063722, 1317490263333009618, 1848334597499123858, 1542423765227403578, 0, 5, 5, 2155634155905833202, 2263667607195867450, 5, 5, 1069976752807213434, 5, 0, 5, 5, 5, 5, 5, 2731637571501512930, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 969196474967522234, 312633857113324050, 861782817548270122, 583131103624165554, 987421988106533778, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1248 = some suffix2327 := by
  have h12 : allH [] run_root_3 suffix2327 = some suffix2327 := rfl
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

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_11.v).add T3_4.v).add v.v) T1_9 T2_11 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix2327 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2329 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2330 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 2641663032966279174, 2443240920842236302, 2353160123016279074, 0, 2380586074737996726, 2074393913199359810, 2254309371875947730, 2092329078152345354, 9, 2731734972980261574, 2569596366753486458, 1921245300797995274, 0, 9, 9, 9, 9, 9, 9, 9, 9, 2217867510915527730, 1929883133050615394, 2389153675491669122, 1641864112054924970, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 2110106171128878794, 5, 1335768604687104074, 9, 1497915697558968498, 9, 2695767740081238654, 0, 9, 9, 9, 9, 9, 9, 9, 9, 5, 9, 1280688055270766090, 5, 1469504884872050538, 5, 1739668033997109370, 1172522490392475690, 618905088504625578, 1280565016495388994, 0, 5, 9, 2344416187816188170, 1507151260224870618, 9, 0, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 5, 5, 9, 9, 1209799447277358446, 5, 177218438064455174, 7557640791137326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_4.v).add T4_11.v).add v.v) T1_9 T2_11 T3_4 T4_11 v

theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix2421 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix2421 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_4_11_2 : run_root_4_11 T5_2 suffix2421 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_4_11_3 : run_root_4_11 T5_3 suffix2421 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix2421 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix2421 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix2421 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_6 ([0, 2289925087404488034, 2397589463522866674, 1676120982391093266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix2425 = some suffix2679 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_7 ([0, 0, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 2560210944088717282, 0, 9, 2659808787551483706, 2965710652023944754, 5, 9, 3055870562552001890, 9, 9, 2857817886682527274, 2668815995396126546, 9, 2974981837148599490, 2334617967842555090, 2064718331444721362, 2478275656203367834, 5, 2469884165944767674, 5, 2127698941582505170, 1794722487871731402, 2271409363585332570, 1956526481811175186, 2280944328211690562, 2370594039968822330, 0, 2524797383954888738, 5, 5, 5, 2740926305862653722, 2578875703725856802, 5, 5, 2407800662335584274, 2191724465446426826, 2488794940855277618, 2254739469699225850, 2650968774193600226, 2434866189025294346, 2740917526949598890, 0, 5, 5, 5, 5, 5, 5, 5, 5, 9, 2615317152612612514, 5, 5, 9, 2858406159762962570, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1479690141353113690, 1151094262478141802, 1623532487563016322, 5, 1920875985201264322, 1533750877452474538, 2019576833711797946, 1614472468850800818, 0, 5, 3001677884981679690, 2803739111645132642, 5, 3154765122451272678, 2424043430607844866, 5, 2460089820253254698, 0, 5, 5, 5, 5, 5, 5, 2911790241020868122, 2596704954810890234, 5, 5, 5, 5, 5, 5, 4004043112915157942, 0, 9, 2794960645168461674, 3127901691001402794, 2920832573107713938, 9, 3199748101497304794, 9, 2677990346187937586, 3074043402404967578, 0, 5, 5, 5, 5, 9, 9, 5, 5, 9, 9, 3637142099133584722, 3290426174059796258, 9, 9, 3988256010589066134, 3637010097608824202, 5, 5, 5, 5, 5, 5, 5, 5, 9, 2686838734732318730, 5, 5, 9, 9, 3762381455934616430, 3199501501965792818, 9, 9, 3483616199625740918, 0, 9, 9, 9, 4014969401500398802, 9, 4284974513428263878, 9, 9, 9, 3997096049716728830, 9, 9, 9, 4339150011129082526, 9, 5, 5, 9, 9, 9, 4185438689570058638, 3618002376587211898, 9, 4049987670376444646, 2577996859087779242, 5, 5, 5, 2604886455167596394, 17, 2380041060417008882, 1956860750165022642, 2442572443324249250, 1992379314053576602, 2361877093890643698, 2415111126632101530, 4341477390966334622, 0, 5, 3244661159038546782, 0, 5, 5, 5, 5, 5, 5, 5, 5, 4194963990696162038, 3744630055569978706, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3388160586410882194, 2504879526098498618, 2045652714846680962, 2467988806628800106, 1549712277727345394, 5, 1379485702915356834, 32152870358874686, 1504834654069324402, 1131655747571022450, 1541527319946983562, 1684354048284531498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2679
  | decide +kernel

theorem ok_root_4_11_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.l T4_11.l T5_8.l suffix2680 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.l T4_11.l T5_8.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_4_11_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.l T4_11.l T5_8.r suffix2681 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_4_11_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.l T4_11.r T5_8.l suffix2681 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.l T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_4_11_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.l T4_11.r T5_8.r suffix2681 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_4_11_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.r T4_11.l T5_8.l suffix2681 = some suffix2682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.r T4_11.l T5_8.l ([2424996998424296082] ++ tail) = some tail from by
      intro tail
      rfl) suffix2682
  | decide +kernel

theorem ok_root_4_11_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.r T4_11.l T5_8.r suffix2682 = some suffix2682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.r T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2682
  | decide +kernel

theorem ok_root_4_11_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.r T4_11.r T5_8.l suffix2682 = some suffix2682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.l T3_4.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2682
  | decide +kernel

theorem ok_root_4_11_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.r T4_11.r T5_8.r suffix2682 = some suffix2682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.l T3_4.r T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2682
  | decide +kernel

theorem ok_root_4_11_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.l T4_11.l T5_8.l suffix2682 = some suffix2690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.l T4_11.l T5_8.l ([0, 5, 5, 2137742773849643290, 2137698484147157346, 5, 1052023832325388842, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2690
  | decide +kernel

theorem ok_root_4_11_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.l T4_11.l T5_8.r suffix2690 = some suffix2690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2690
  | decide +kernel

theorem ok_root_4_11_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.l T4_11.r T5_8.l suffix2690 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.l T4_11.r T5_8.l ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_4_11_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.l T4_11.r T5_8.r suffix2693 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.l T4_11.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_4_11_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.r T4_11.l T5_8.l suffix2693 = some suffix2875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.r T4_11.l T5_8.l ([0, 2596863636646819994, 5, 5, 5, 2803853443674208346, 2497634816773954058, 2956553378021898482, 2569181730610912178, 2380822959137028266, 1876560289251883642, 0, 5, 5, 5, 5, 5, 5, 5, 5, 2732270099925268738, 2182953691256617770, 2849152158803040570, 5, 3020351174423795666, 2479997997429668378, 3209211701157050306, 2551712075881642626, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2452484385392105738, 1605860011198643246, 5, 5, 1705291003671223194, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 1, 9, 1, 9, 1, 9, 9, 1, 9, 1, 9, 1, 9, 5, 9, 5, 1, 9, 9, 21, 9, 9, 1, 0, 9, 3128094139896060074, 5, 5, 9, 3380076048631453658, 3969643031136564674, 3465142776813844514, 3326429072425629338, 2804037543152630010, 3591754095930504770, 2938696489033005378, 9, 2263, 3987772130983769314, 3370637772258801674, 5, 5, 5, 5, 9, 5, 5, 5, 2857500832197023642, 1974777309395155738, 2937949658997061522, 2091237341271161570, 9, 2397623514015201794, 3360831013704955442, 2468981536087603698, 0, 5, 1, 5, 1, 2884600448067566194, 1, 2857059683900848826, 1, 1939424999714430102, 1, 2019917686821092534, 1, 2299335085796375490, 1, 2361690181871860758, 1, 5, 5, 5, 1, 5, 5, 844346985610739430, 1, 5, 1, 1086943626325393070, 1, 1315910017387331134, 1, 5, 5, 5, 5, 5, 5, 1425567729372191210, 21, 1398035795415136818, 601030268052044966, 1794484933104376274, 862266061078871334, 1703493749230795386, 563968368172859126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2875
  | decide +kernel

theorem ok_root_4_11_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.r T4_11.l T5_8.r suffix2875 = some suffix2879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.r T4_11.l T5_8.r ([0, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2879
  | decide +kernel

theorem ok_root_4_11_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.r T4_11.r T5_8.l suffix2879 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_11.r T3_4.r T4_11.r T5_8.l ([0, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1632581799735458894, 5, 0, 5, 5, 5, 5, 3582183732586477146, 2929108559406823738, 5, 5, 3969124191076087034, 3297955450288338986, 3815460681524704610, 3234363928981010506, 5, 5, 17, 5, 5, 5, 5, 3297195456165049970, 2531442352887691738, 5, 1847395766197288574, 2783230344788883674, 1999603232937450774, 5, 5, 1765418022165322418, 869201215827254918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_4_11_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.r T4_11.r T5_8.r suffix2936 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_4.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_11.r T3_4.r T4_11.r T5_8.r ([1014291237578969086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel

theorem ok_root_4_11_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.r T2_11.l T3_4.l T4_11.l T5_8.l suffix2937 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.r T2_11.l T3_4.l T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel

theorem ok_root_4_11_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.r T2_11.l T3_4.l T4_11.l T5_8.r suffix2937 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_4.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.r T2_11.l T3_4.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_11
