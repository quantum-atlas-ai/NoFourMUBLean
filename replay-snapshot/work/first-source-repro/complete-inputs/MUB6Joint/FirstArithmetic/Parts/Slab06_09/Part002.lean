import MUB6Joint.FirstArithmetic.Parts.Slab06_09.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_3_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_3.l T5_8.l suffix1781 = some suffix2090 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.l T2_9.r T3_8.r T4_3.l T5_8.l suffix1782 = some suffix2090
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1986)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1870)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1831)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1799)
            · exact ok_root_8_3_8_b12_b0
            · exact ok_root_8_3_8_b12_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1843)
            · exact ok_root_8_3_8_b12_b2
            · exact ok_root_8_3_8_b12_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1928)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1895)
            · exact ok_root_8_3_8_b12_b4
            · exact ok_root_8_3_8_b12_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1947)
            · exact ok_root_8_3_8_b12_b6
            · exact ok_root_8_3_8_b12_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1982)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1981)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
            · exact ok_root_8_3_8_b12_b8
            · exact ok_root_8_3_8_b12_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1981)
            · exact ok_root_8_3_8_b12_b10
            · exact ok_root_8_3_8_b12_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1984)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1983)
            · exact ok_root_8_3_8_b12_b12
            · exact ok_root_8_3_8_b12_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1985)
            · exact ok_root_8_3_8_b12_b14
            · exact ok_root_8_3_8_b12_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2086)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2002)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2000)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1987)
            · exact ok_root_8_3_8_b12_b16
            · exact ok_root_8_3_8_b12_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2001)
            · exact ok_root_8_3_8_b12_b18
            · exact ok_root_8_3_8_b12_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2019)
            · exact ok_root_8_3_8_b12_b20
            · exact ok_root_8_3_8_b12_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2059)
            · exact ok_root_8_3_8_b12_b22
            · exact ok_root_8_3_8_b12_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2087)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2087)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2086)
            · exact ok_root_8_3_8_b12_b24
            · exact ok_root_8_3_8_b12_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2087)
            · exact ok_root_8_3_8_b12_b26
            · exact ok_root_8_3_8_b12_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2089)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2088)
            · exact ok_root_8_3_8_b12_b28
            · exact ok_root_8_3_8_b12_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2089)
            · exact ok_root_8_3_8_b12_b30
            · exact ok_root_8_3_8_b12_b31

theorem ok_root_8_3_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_3.l T5_8.r suffix2090 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_3.l T5_8.r ([0, 2019039056121912414, 9, 934611718561939318, 9, 0, 1452229017577986794, 9, 430412549633089078, 9, 5, 5, 610864766839168270, 5, 5, 9, 9, 9, 5, 5, 5, 9, 1262131506349317662, 9, 510843225306382334, 9, 1078201343979560334, 249389178591404030, 241137893320794110, 96776466104811518, 1632063997400382886, 9, 772509018421108734, 9, 1605632312731507766, 5, 637858997382160238, 277228091200667646, 808037421425016830, 0, 7399038572273582, 9, 9, 9, 7663316248043294, 9, 7689369251733318, 21, 9, 9, 9, 9, 5, 9, 7983806632304598, 9, 340198715313836030, 9, 268404840606388222, 9, 142374913822326782, 25035221935075326, 106504222921674750, 9, 9, 9, 9, 9, 340823315218784254, 9, 259846302216470526, 9, 9, 9, 9, 2101352962495356118, 9, 1201177506040807422, 9, 2153349946082209790, 1434053518940532734, 9, 0, 1459541268288368638, 17, 969726082047275006, 9, 1158416343508275198, 681250381783855102, 735961478784774142, 456659394849288190, 1712340505164156926, 9, 1163776329550073854, 9, 1451726025494405118, 861772332682584062, 943513767756476414, 610063025303597054, 17, 1316181843462426622, 17, 1540861014397030398, 17, 1113867589200760830, 1, 1937220989337341950, 1460652929817104382, 9, 1739493992046530558, 1163126045530525694, 1271827509987340286, 906957213570641918, 1208355955223416830, 0, 718104873012113406, 9, 583339837170257918, 9, 529261843841634302, 330945409869950974, 412431998743425022, 250135561415274494, 880524438709850110, 9, 718667470702612478, 9, 700662246301585406, 466273099220062206, 556749265126838270, 9, 1042055890672578558, 9, 871306072686841854, 9, 862184824836829182, 1, 709387806956433406, 1, 1163916680022306814, 9, 13, 9, 1006546037338173438, 736189717482844158, 835681870151626750, 619359915380371454, 880296504585408510, 2343595848632389438, 1803832396015349454, 2082924095397707774, 1479160811594956798, 1506946870320037886, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_8_3_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_3.r T5_8.l suffix2244 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_8.r T4_3.r T5_8.l ([0, 1957825595880508218, 1282136118834859350, 13, 1616154556144241926, 638741530870353918, 422515937767903070, 13, 1372740274900237990, 13, 1975796013178580222, 1336117740953284350, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_8_3_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_3.r T5_8.r suffix2258 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_8.r T4_3.r T5_8.r ([0, 466755974381891582, 9, 268843795315437422, 376939746583052286, 9, 25869824224923646, 9, 836517636967325694, 9, 1159879221936115574, 862932320978014206, 9, 538954356588548094, 1200956976164769790, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_8_3_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_3.l T5_8.l suffix2274 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_8_3_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_3.l T5_8.r suffix2274 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_8_3_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_3.r T5_8.l suffix2274 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_8_3_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_3.r T5_8.r suffix2274 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_8_3_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_3.l T5_8.l suffix2274 = some suffix2284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_3.l T5_8.l ([0, 2937382104452824010, 2197762701101039294, 5, 1370502663811391486, 2100137584619122502, 3689776635583569310, 2603631059315834878, 2371303538701893318, 1731273775282647038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2284
  | decide +kernel

theorem ok_root_8_3_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_3.l T5_8.r suffix2284 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_3.l T5_8.r ([0, 1, 1819917326836232190, 1325642478784917502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_3_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_3.r T5_8.l suffix2288 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_8.r T4_3.r T5_8.l ([1794763897038401534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_8_3_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_3.r T5_8.r suffix2289 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_8.r T4_3.r T5_8.r ([639850212352851598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_8_3_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_3.l T5_8.l suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_8_3_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_3.l T5_8.r suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_8_3_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_3.r T5_8.l suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_8_3_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_3.r T5_8.r suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_8_3_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_3.l T5_8.l suffix2290 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_3.l T5_8.l ([0, 3474439157167361206, 2793753499566092198, 2037975595020930846, 2731424384762498574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_8_3_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_3.l T5_8.r suffix2295 = some suffix2303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_3.l T5_8.r ([0, 2036841560990961662, 17, 1560268966094344190, 1, 2181624711179898878, 1767829986776575942, 1416312159601168382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2303
  | decide +kernel

theorem ok_root_8_3_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_3.r T5_8.l suffix2303 = some suffix2304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_8.r T4_3.r T5_8.l ([2344466660345130566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2304
  | decide +kernel

theorem ok_root_8_3_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_3.r T5_8.r suffix2304 = some suffix2305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_8.r T4_3.r T5_8.r ([1888411228371364894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2305
  | decide +kernel

theorem ok_root_8_3_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_6 T2_9 T3_8 T4_3 T5_8 suffix723 = some suffix2305 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_9 T3_8 T4_3 T5_8 suffix724 = some suffix2305
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2274)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1771)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix865)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix859)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix858)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix864)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1733)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1666)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1761)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1781)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1779)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1776)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2244)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2090)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2258)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2290)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2274)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2274)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2274)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2288)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2284)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2289)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2290)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2290)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2290)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2290)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2303)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2295)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2304)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix2305 = some suffix2311 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([0, 653969694077145086, 1078138594222989310, 844531594861379582, 1622572397713977342, 1560216610652164094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2311
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix2311 = some suffix2312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([968281147825835198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2312
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix2312 = some suffix2312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2312
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix571 = some suffix2312 := by
  have h12 : allH [] run_root_8_3 suffix2312 = some suffix2312 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

theorem ok_root_8_4 : run_root_8 T4_4 suffix2312 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 0, 8070989476525946, 7539594915375354, 431122915557879086, 7354512614656698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix195 = some suffix2318 := by
  have h12 : allH [] run_root_8 suffix2318 = some suffix2318 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add v.v) T1_6 T2_9 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix2318 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix2318 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([3573609821902604362, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_2.v).add v.v) T1_6 T2_9 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix2320 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_7 ([0, 9, 0, 9, 9, 9, 9, 9, 9, 9, 4609385440809383410, 4132689017652127826, 9, 9, 3538036811108363138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel

theorem ok_root_9_2_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_8.l suffix2336 = some suffix2337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_8.l ([4472918851215418698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2337
  | decide +kernel

theorem ok_root_9_2_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_8.r suffix2337 = some suffix2337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2337
  | decide +kernel

theorem ok_root_9_2_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_8.l suffix2337 = some suffix2445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_8.l ([0, 9, 3807340481997087302, 0, 3779799915763253846, 3397125888832160510, 13, 13, 9, 4563822074637304262, 4140043905671431174, 4474277847226679734, 0, 13, 3461020708955496990, 13, 5, 5, 3745011368303661470, 5, 5, 3529040896186774070, 13, 4077310170011124174, 3279768416400213146, 3798280507143832126, 2676453192309556714, 3834485225901523526, 3501456347954119382, 2469832966949381634, 4365813225054527814, 3599849445393273874, 4203938725158297974, 3100196177585968450, 4086915503477662166, 3370596872754091082, 3844011394644099638, 2848478383292618082, 9, 3825363677252461890, 9, 3091875072047994690, 9, 3536780657729447314, 3107492449060165722, 9, 2397343821423372770, 4608400372957021086, 4490352707787023762, 0, 9, 9, 9, 9, 9, 9, 9, 4608989299166331302, 9, 4609182581116961246, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 4589906888344560174, 3580370462701553146, 4499808507199603366, 2864297924532250682, 9, 3279447358409868778, 3942184588002231142, 2576964981385701338, 4608426710233170534, 4076100707572770106, 4557998390361906350, 1703, 4554797282903155214, 3662600772401841474, 4473987575997792870, 2432779424141282586, 4607216860418766018, 4382010030941754962, 2747202955495041674, 9, 9, 2639117220850981618, 4607841056865363122, 17, 4607849393120458202, 3242598794170935954, 9, 4021722881777272738, 4212249876608320946, 3368700480416484066, 9, 4031887144667211458, 9, 3037277103664769482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2445
  | decide +kernel

theorem ok_root_9_2_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_8.r suffix2445 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_8.r ([0, 2207828142922431234, 1623358546999688278, 1864498189024250874, 2305850969869938094, 1559230303704420350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_9_2_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_8.l suffix2451 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_9_2_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_8.r suffix2451 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_9_2_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_8.l suffix2451 = some suffix2453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_8.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2453
  | decide +kernel

theorem ok_root_9_2_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_8.r suffix2453 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_8.r ([1150954418709270526] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_9_2_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_8.l suffix2454 = some suffix2455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_8.l ([4608787350246684402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2455
  | decide +kernel

theorem ok_root_9_2_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_8.r suffix2455 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_8.r ([4265832022171195482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_9_2_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_8.l suffix2456 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_8.l ([0, 4609209614335865502, 4608814082697557042, 4609798729045299926, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4609280223770153198, 5, 4609632093260533958, 3442918169738482914, 5, 5, 4186575237485744542, 3200119759781762282, 5, 5, 5, 5, 5, 5, 5, 5, 4609552936203981638, 4240046686866691418, 4493118957985264614, 3511114063037863802, 5, 5, 5, 5, 5, 5, 5, 4608848544656745586, 4608167062711211618, 4609419701923644842, 0, 4608822234014352038, 4607912466000450706, 1703, 4553842908171769490, 4609165659255169598, 4077283781890544818, 4609508612200718966, 3419164447808167622, 4609156202320069366, 4608593630910067922, 4609472522399892334, 4194692928632788706, 4609455647150305934, 5, 4609833672924533470, 3789337891583302754, 4608315758393754810, 4363995590894340066, 4608460352628745674, 3985692432063998714, 4608698787469304890, 4607551404437595914, 4608935890853856554, 4607243214277757738, 21, 4607752551592871882, 4608934981260060138, 4607751512445537082, 4609041556242662498, 4608316132385982202, 4609348938336331082, 4608548571666192938, 9, 4608761296270833394, 9, 0, 9, 3735493995121136834, 9, 3281026256934041106, 9, 9, 9, 3038122147891115490, 4609711077118030366, 5, 4610150812881670726, 3556132536184739298, 9, 5, 9, 3434790758979286362, 9, 4356089143308551762, 9, 3752989010760821050, 9, 9, 9, 9, 4608822542823405074, 4609718906315703458, 4609332501008406746, 9, 9, 9, 3853264539932620698, 4608830571194505090, 4609902766231099146, 0, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 21, 4608705279138888458, 21, 5, 4609700421715699090, 4609392327230814698, 21, 21, 5, 4609596152240362938, 4483240370943039434, 4610316843105163090, 4263292711840258946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_9_2_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_8.r suffix2600 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_8.r ([0, 5, 2623147679466658362, 2335401289724205786, 5, 5, 5, 4138816490696899058, 2847091543393705750, 1586127251005997054, 3833495665690868386, 0, 2640741054588180602, 1677375131598461738, 1, 1596723977571703346, 5, 5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1208638760787861502, 5, 2884337740478946590, 1983309909407571774, 5, 2848041615325404574, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_9_2_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_8.l suffix2639 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_8.l ([3952193949045143882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_9_2_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_8.r suffix2640 = some suffix2641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_8.r ([3726618255889013378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2641
  | decide +kernel

theorem ok_root_9_2_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_8.l suffix2641 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_8.l ([0, 3299902671586154594, 5, 9, 9, 3029219564628142658, 4429628621203707914, 9, 3601704379939298042, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_9_2_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_8.r suffix2651 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_8.r ([0, 5, 1759116775519436798, 5, 2389874982080486750, 5, 2012114048857939630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_9_2_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_8.l suffix2658 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_9_2_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_8.r suffix2658 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_9_2_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_8.l suffix2658 = some suffix2667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_8.l ([0, 9, 2900325608052923178, 9, 9, 3743980398463355042, 3625404812766481550, 9, 2892730000793553914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2667
  | decide +kernel

theorem ok_root_9_2_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_8.r suffix2667 = some suffix2670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_8.r ([0, 17, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2670
  | decide +kernel

theorem ok_root_9_2_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_8.l suffix2670 = some suffix2670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2670
  | decide +kernel

theorem ok_root_9_2_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_8.r suffix2670 = some suffix2670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2670
  | decide +kernel

theorem ok_root_9_2_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_8.l suffix2670 = some suffix2671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_8.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2671
  | decide +kernel

theorem ok_root_9_2_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_8.r suffix2671 = some suffix2672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_8.r ([1469874071132188670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2672
  | decide +kernel

theorem ok_root_9_2_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_8.l suffix2672 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_8.l ([4608017245070952650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_9_2_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_8.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_9_2_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_8.l suffix2673 = some suffix2686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_8.l ([0, 4607401076488726842, 4374826792627120506, 4607531539845058454, 4401045141311875466, 9, 3442590938300288294, 4392742971016806398, 4608821473326152298, 4186660684795791986, 4150367601476337662, 3288974956149116798, 3406745017423794174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2686
  | decide +kernel

theorem ok_root_9_2_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_8.r suffix2686 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_8.r ([0, 2756543470559145982, 1, 1, 2892693045186002942, 1, 1, 2614121323903549438, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_9_2_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_8.l suffix2697 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_8.l ([3717610549099751842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_9_2_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_8.r suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_9_2_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_8.l suffix2698 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_8.l ([0, 9, 9, 9, 3317571947915767094, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_9_2_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_8.r suffix2705 = some suffix2713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_8.r ([0, 1, 1, 2308448784114016254, 1, 1957643413714128894, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2713
  | decide +kernel

theorem ok_root_9_2_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_2.v).add T5_8.v) T1_6 T2_9 T3_9 T4_2 T5_8 suffix2335 = some suffix2713 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_9 T3_9 T4_2 T5_8 suffix2336 = some suffix2713
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2658)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2454)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2451)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2337)
            · exact ok_root_9_2_8_b0
            · exact ok_root_9_2_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2445)
            · exact ok_root_9_2_8_b2
            · exact ok_root_9_2_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2451)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2451)
            · exact ok_root_9_2_8_b4
            · exact ok_root_9_2_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2453)
            · exact ok_root_9_2_8_b6
            · exact ok_root_9_2_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2456)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2455)
            · exact ok_root_9_2_8_b8
            · exact ok_root_9_2_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
            · exact ok_root_9_2_8_b10
            · exact ok_root_9_2_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2641)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2640)
            · exact ok_root_9_2_8_b12
            · exact ok_root_9_2_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2651)
            · exact ok_root_9_2_8_b14
            · exact ok_root_9_2_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2672)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2670)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2658)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2658)
            · exact ok_root_9_2_8_b16
            · exact ok_root_9_2_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2667)
            · exact ok_root_9_2_8_b18
            · exact ok_root_9_2_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2670)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2670)
            · exact ok_root_9_2_8_b20
            · exact ok_root_9_2_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2671)
            · exact ok_root_9_2_8_b22
            · exact ok_root_9_2_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2697)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
            · exact ok_root_9_2_8_b24
            · exact ok_root_9_2_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2686)
            · exact ok_root_9_2_8_b26
            · exact ok_root_9_2_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2698)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2698)
            · exact ok_root_9_2_8_b28
            · exact ok_root_9_2_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2705)
            · exact ok_root_9_2_8_b30
            · exact ok_root_9_2_8_b31


end MUB6Joint.Seed0Native.Slab06_09
