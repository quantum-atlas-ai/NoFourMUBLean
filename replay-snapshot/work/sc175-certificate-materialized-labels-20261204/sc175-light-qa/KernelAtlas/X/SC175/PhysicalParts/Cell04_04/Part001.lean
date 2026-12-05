import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_1_3 : run_root_7_1 T5_3 suffix1110 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_3 ([0, 203232082211409918, 391821566049180846, 0, 21, 1684441867877699582, 743647041881829374, 1234548754994851838, 104629523892301334, 5686637113167790, 17, 1792440619837468670, 589980318675971790, 0, 519, 519, 519, 519, 519, 519, 1131221402638372862, 519, 519, 501469658802486798, 519, 395, 1567762368096202750, 519, 519, 519, 0, 21, 0, 519, 519, 519, 519, 21, 519, 519, 519, 519, 519, 21, 0, 1738396450052362070, 17, 1810454748355947686, 0, 519, 519, 395, 395, 395, 519, 395, 395, 395, 395, 395, 1139418941066604286, 17, 0, 0, 519, 519, 519, 519, 519, 519, 519, 519, 530806688742367238, 1216193554061854246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_4 : run_root_7_1 T5_4 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_5 : run_root_7_1 T5_5 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_6 : run_root_7_1 T5_6 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_7 : run_root_7_1 T5_7 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_8 : run_root_7_1 T5_8 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_9 : run_root_7_1 T5_9 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_10 : run_root_7_1 T5_10 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1_11 : run_root_7_1 T5_11 suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix334 = some suffix1184 := by
  have h12 : allH [] run_root_7_1 suffix1184 = some suffix1184 := rfl
  have h11 := prepend (f := run_root_7_1) ok_root_7_1_11 h12
  have h10 := prepend (f := run_root_7_1) ok_root_7_1_10 h11
  have h9 := prepend (f := run_root_7_1) ok_root_7_1_9 h10
  have h8 := prepend (f := run_root_7_1) ok_root_7_1_8 h9
  have h7 := prepend (f := run_root_7_1) ok_root_7_1_7 h8
  have h6 := prepend (f := run_root_7_1) ok_root_7_1_6 h7
  have h5 := prepend (f := run_root_7_1) ok_root_7_1_5 h6
  have h4 := prepend (f := run_root_7_1) ok_root_7_1_4 h5
  have h3 := prepend (f := run_root_7_1) ok_root_7_1_3 h4
  have h2 := prepend (f := run_root_7_1) ok_root_7_1_2 h3
  have h1 := prepend (f := run_root_7_1) ok_root_7_1_1 h2
  have h0 := prepend (f := run_root_7_1) ok_root_7_1_0 h1
  exact h0

noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_2.v).add v.v) T1_4 T2_4 T3_7 T4_2 v

theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_0 ([2462577098976384866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix1185 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_1 ([0, 2091719721999753126, 1975127509807807742, 2524110124763135582, 2362806512976960346, 2470945680889297794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_7_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_2.l suffix1192 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_2.l ([1645691835940126406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_7_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_2.r suffix1193 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_2.r ([0, 1847406086628913150, 1478128973507661822, 1, 1, 1352462800389705726, 789610239981826046, 1469890290124197886, 952073751751389182, 2414515956403359742, 2054184564333031422, 2459938620063961086, 1, 2171743123652263934, 1604299170131783678, 2262232501230383102, 1730826166583250942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_7_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_2.l suffix1210 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_2.l ([1857884385755213662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_7_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_2.r suffix1211 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_2.r ([1407401905191464958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_7_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_2.l suffix1212 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_2.l ([1290527590132653718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_7_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_2.r suffix1213 = some suffix1214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_2.r ([151064726786134014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1214
  | decide +kernel

theorem ok_root_7_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_2.l suffix1214 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_2.l ([1759113057728712062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_7_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_2.r suffix1215 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_2.r ([908073466029535230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_7_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_2.l suffix1216 = some suffix1217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_2.l ([2478589486161968670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1217
  | decide +kernel

theorem ok_root_7_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_2.r suffix1217 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_2.r ([2090607360857055230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_7_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_2.l suffix1218 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_7_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_2.r suffix1218 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_2.r ([2343850933658160702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_7_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_2.l suffix1219 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_7_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_2.r suffix1219 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_2.r ([1875511757060894054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_7_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_2.l suffix1220 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_7_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_2.r suffix1220 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_2.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_7_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.l suffix1221 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.l ([0, 2622059890691129342, 2306755526998757374, 2640386258495373310, 2325081886221430782, 2469249155054444542, 700684010740776758, 2496613469859733502, 2046262805994975230, 3243309425346789374, 2882916430506131454, 2919323094528229374, 3270827195483414174, 2901255292647473150, 13, 2919757530923368366, 2721236234452061982, 2459816676257828862, 9, 2478151848761765886, 2685396046627200870, 0, 195, 195, 195, 195, 195, 195, 195, 195, 519, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 2721714711005650942, 0, 195, 195, 195, 195, 195, 195, 3081215997905924094, 195, 195, 195, 195, 3234592754809020414, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 3324427463046930254, 3053965598577197054, 3081382659833921534, 3743472084890681102, 0, 519, 519, 519, 519, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 519, 195, 519, 195, 519, 519, 519, 519, 519, 519, 519, 519, 3509834634755604030, 3252892115960086526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_7_2_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l suffix1343 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l ([1937434399048527870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_7_2_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r suffix1344 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r ([1541144467130707966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_7_2_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l suffix1345 = some suffix1346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l ([1964785575490138110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1346
  | decide +kernel

theorem ok_root_7_2_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r suffix1346 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r ([1577520460787060734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_7_2_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l suffix1347 = some suffix1348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l ([218329128190812158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1348
  | decide +kernel

theorem ok_root_7_2_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r suffix1348 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r ([6264946939735982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_7_2_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l suffix1349 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l ([0, 1, 1, 1, 1, 1586633127128797182, 1095899613046157310, 1631765742995173374, 1, 2468823584091967486, 1, 1, 1, 2297941524415582206, 1739649746716454910, 2334097710189686782, 1784799929007443966, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 2477945183994884094, 1, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_7_2_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r ([641993305488977918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_7_2_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l ([2495528273483608062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_7_2_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r suffix1384 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r ([2099176880533450750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_7_2_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l suffix1385 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l ([2531952542576611326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_7_2_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r suffix1386 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r ([2135618784766316542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_7_2_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l suffix1387 = some suffix1420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix1420
  | decide +kernel

theorem ok_root_7_2_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r suffix1420 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r ([0, 519, 1838118288620515326, 2225436119915614206, 1829242953472602110, 519, 21, 1856448650807578622, 1244166505732165630, 519, 2342221889979944958, 2738573240097787902, 2333364129842401278, 519, 519, 2009386225787736062, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_7_2_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l ([1515368921948901370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_7_2_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r suffix1453 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r ([0, 1, 1, 1, 1, 1892635614325682174, 1280344698927034366, 1937807778276052990, 1, 2747721039418675198, 2324497565021917182, 1, 1, 2720927547619340286, 2036583582245523454, 2766139246747873278, 2081777719248572414, 1031, 1031, 1, 1031, 610124283412553726, 1031, 966335131094597630, 1031, 2729715600118648830, 1031, 2747870590104350718, 1031, 519, 1031, 1267649180497932286, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_7_2_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l suffix1486 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l ([2090495531178045438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_7_2_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r suffix1487 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r ([1694205564950810622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_7_2_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l suffix1488 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l ([2117855495139512318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_7_2_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r suffix1489 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r ([1721591951551025150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_2_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l suffix1490 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_7_2_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r suffix1523 = some suffix1556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r ([0, 195, 987479885181439998, 195, 195, 195, 195, 195, 195, 195, 519, 195, 519, 195, 519, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 519, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1556
  | decide +kernel

theorem ok_root_7_2_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l suffix1556 = some suffix1589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1589
  | decide +kernel

theorem ok_root_7_2_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r suffix1589 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1031, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_7_2_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l suffix1622 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l ([2648571822000263166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

theorem ok_root_7_2_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r suffix1623 = some suffix1624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r ([2225207618847657982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1624
  | decide +kernel

theorem ok_root_7_2_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l suffix1624 = some suffix1625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l ([2676006484041322494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1625
  | decide +kernel

theorem ok_root_7_2_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r suffix1625 = some suffix1626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r ([2252659907442839550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1626
  | decide +kernel

theorem ok_root_7_2_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l suffix1626 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l ([0, 519, 519, 195, 195, 195, 195, 195, 195, 519, 519, 519, 519, 519, 519, 519, 519, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 519, 519, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_7_2_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r suffix1659 = some suffix1692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 519, 195, 519, 195, 195, 519, 519, 519, 519, 519, 519, 195, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix1692
  | decide +kernel

theorem ok_root_7_2_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l suffix1692 = some suffix1725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l ([0, 195, 195, 3036162332346404862, 195, 195, 195, 195, 195, 519, 519, 3661915595268800510, 3207131777746317310, 519, 519, 3941542482364956238, 3527027096783519742, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 3670905391165030398, 1031, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1725
  | decide +kernel

theorem ok_root_7_2_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r suffix1725 = some suffix1758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r ([0, 195, 1031, 1031, 1031, 195, 195, 195, 195, 519, 519, 1031, 1031, 519, 519, 1031, 1031, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 1031, 1031, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1758
  | decide +kernel

theorem ok_root_7_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.r suffix1342 = some suffix1758 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.r suffix1343 = some suffix1758
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
            · exact ok_root_7_2_2_b17_b0
            · exact ok_root_7_2_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_7_2_2_b17_b2
            · exact ok_root_7_2_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_7_2_2_b17_b4
            · exact ok_root_7_2_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
            · exact ok_root_7_2_2_b17_b6
            · exact ok_root_7_2_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1384)
            · exact ok_root_7_2_2_b17_b8
            · exact ok_root_7_2_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_7_2_2_b17_b10
            · exact ok_root_7_2_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_7_2_2_b17_b12
            · exact ok_root_7_2_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_7_2_2_b17_b14
            · exact ok_root_7_2_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_7_2_2_b17_b16
            · exact ok_root_7_2_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_7_2_2_b17_b18
            · exact ok_root_7_2_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_7_2_2_b17_b20
            · exact ok_root_7_2_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
            · exact ok_root_7_2_2_b17_b22
            · exact ok_root_7_2_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
            · exact ok_root_7_2_2_b17_b24
            · exact ok_root_7_2_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_7_2_2_b17_b26
            · exact ok_root_7_2_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_7_2_2_b17_b28
            · exact ok_root_7_2_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_7_2_2_b17_b30
            · exact ok_root_7_2_2_b17_b31

theorem ok_root_7_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_2.l suffix1758 = some suffix1767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_2.l ([0, 2352402259149271038, 2109611937320603646, 2955707764031193086, 13, 2505472230279532542, 2298710726894325758, 3099761748395245566, 3163294958143856470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1767
  | decide +kernel

theorem ok_root_7_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_2.r suffix1767 = some suffix1848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_2.r ([0, 1, 1, 1614269360772444158, 1078456033323102206, 2577353216017248254, 1, 2424713785331388414, 1839290712212975614, 13, 1956682987502292990, 2154191872005017598, 1757937141706166270, 1661569736063254526, 1269084381151977470, 1317366715647455230, 2712408762910167038, 2298078207437598718, 1, 0, 3054299747325931518, 2658062617585135614, 1, 3216639671521034238, 195, 2640447771553337342, 13, 3234293949806899198, 13, 13, 3563249193150898174, 13, 3063298322143703038, 195, 2712202578600906750, 195, 195, 3243771323384557566, 195, 3680061977997393918, 3243292524633067518, 3279453108445302782, 4013688037156904582, 195, 13, 3617433168974675966, 0, 1031, 1031, 1, 1, 195, 1031, 2010102918184677374, 1031, 1031, 1031, 1, 1031, 1031, 1031, 2838500288643067902, 1031, 195, 1031, 2306975850423242750, 1031, 195, 195, 195, 195, 1031, 1031, 1031, 1031, 195, 195, 1031, 1031, 2668198375868411902, 2064778496497790974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1848
  | decide +kernel

theorem ok_root_7_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_2.l T5_2.l suffix1848 = some suffix1983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_2.l T5_2.l ([0, 2172810903953079854, 1042539699865280510, 2263146779492064718, 1416663563735404526, 674893439043553106, 1273581918073989354, 2965514807776778810, 2623223643977767674, 13, 2641449148778187538, 2389977646297343538, 13, 1561997907303856054, 0, 195, 195, 195, 195, 1462447228763748354, 195, 195, 195, 519, 195, 195, 195, 994100165306480638, 195, 891180997582780622, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1224021459488208626, 195, 195, 195, 2596509908307656102, 0, 195, 195, 195, 195, 195, 195, 195, 3065218522879485466, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 2156463366815765318, 900715930633224702, 1337309612367971626, 3298877937066236066, 0, 519, 519, 3753284102492862714, 195, 5, 519, 3443371358022493410, 519, 519, 519, 13, 519, 519, 519, 519, 195, 3915387300673394842, 195, 3601076509893268318, 519, 3538034911194629094, 195, 519, 519, 519, 519, 519, 519, 3646033341279364094, 519, 3172926681148062050, 0, 3672307270155475258, 195, 195, 13, 195, 13, 13, 13, 13, 13, 13, 3825394472979847426, 195, 3735392849176516978, 195, 3474993312487605354, 195, 195, 13, 519, 13, 13, 3502014910260241466, 13, 3038557565264757654, 2624582641637016214, 2669455909984027850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1983
  | decide +kernel

theorem ok_root_7_2_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix1984 = some suffix1985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l ([7376720553298946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1985
  | decide +kernel

theorem ok_root_7_2_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix1985 = some suffix1986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r ([7083537469271230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1986
  | decide +kernel

theorem ok_root_7_2_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix1986 = some suffix1987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l ([358547449727676414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1987
  | decide +kernel

theorem ok_root_7_2_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix1987 = some suffix1988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r ([7364634547277318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1988
  | decide +kernel

theorem ok_root_7_2_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix1988 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l ([8318101076772714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_7_2_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix1989 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_7_2_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix1989 = some suffix1990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l ([8651626938108138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1990
  | decide +kernel

theorem ok_root_7_2_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix1990 = some suffix1991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1991
  | decide +kernel

theorem ok_root_7_2_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix1991 = some suffix2014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l ([0, 519, 519, 3082054243968138262, 2127124091678982142, 13, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix2014
  | decide +kernel

theorem ok_root_7_2_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix2014 = some suffix2032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r ([0, 519, 645899036924063742, 2478351991784586862, 519, 519, 519, 519, 519, 519, 21, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix2032
  | decide +kernel

theorem ok_root_7_2_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix2032 = some suffix2033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l ([894615443911773286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2033
  | decide +kernel

theorem ok_root_7_2_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix2033 = some suffix2034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r ([457652231724994558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2034
  | decide +kernel

theorem ok_root_7_2_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix2034 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l ([1498832268677612898] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_7_2_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix2035 = some suffix2036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r ([35743782987277602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2036
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
