import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_11.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_7 : run_root_4 T4_7 suffix14180 = some suffix14182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14182
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix14182 = some suffix14182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14182
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix14182 = some suffix14182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14182
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix14182 = some suffix14182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14182
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix14182 = some suffix14182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14182
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix723 = some suffix14182 := by
  have h12 : allH [] run_root_4 suffix14182 = some suffix14182 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix14182 = some suffix14231 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 3904629591500900738, 3332672216850171242, 2775672820551700486, 2128305968313655302, 216168519839812074, 1886168223848598242, 0, 2918886709328889178, 2559597027615547398, 2326270945429905414, 13, 0, 3165439018543591430, 2949625982320579334, 3346171397321147094, 2706045881138561030, 2859781585214826114, 2319351334688960894, 0, 2777760246040192394, 3391032999827588170, 3039744132922015750, 2805291716551460538, 2499003657210291150, 2597652080972064218, 0, 2732368301386698758, 1, 2588767520734990342, 2434972576619294726, 2462293259010760710, 1, 2111456647258083334, 2092945467493224454, 0, 2930769040587640838, 2651659971870315126, 2543261612022214662, 2642670722239569926, 1, 2291900244003344446, 2471630709646336926, 2201247641360355334, 2363614962212049086, 0, 0, 2522630509993915214, 2513517393020449614] ++ tail) = some tail from by
      intro tail
      rfl) suffix14231
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix14231 = some suffix14241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3440758436669957450, 3010299316467826694, 3117647625556558518, 2803186690739879942, 3038041458624327686, 2884813243953729542, 2785347554877609098, 2830022696975201262, 2585328909520206178, 2630197454103902514] ++ tail) = some tail from by
      intro tail
      rfl) suffix14241
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix14241 = some suffix14254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2731207559374146886, 3000887095600754462, 3109976443442962118, 0, 1229480243885515254, 2749872447861721010, 2785707687884597266, 0, 2170742623314279710, 2522023188233063742, 2027718566561779630, 2387399288966688766, 933964480035721214] ++ tail) = some tail from by
      intro tail
      rfl) suffix14254
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix14254 = some suffix14285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 2316323163380531198, 0, 6231360265276750, 232694938336501758, 0, 3217667233333510070, 2803371355393761262, 2956967946720648446, 0, 2802904931856555382, 881310356725570482, 562293995598779414, 566994853276162626, 0, 0, 0, 0, 3254933190152699910, 3434988681682502238, 3502138055814275742, 0, 2541590487037750250, 2685556356279987574, 1936555512403913822, 1864982711443779582, 2278829500032348006, 1720383456196866006, 1626859391289712154, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14285
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix14285 = some suffix14304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 510221772281634350, 0, 2109773007240044534, 0, 2244265141870796222, 5, 0, 5, 0, 0, 0, 2813254438274893546, 2713017870364363722, 2856623494929530326, 1703416187017735358, 2044757373143633422, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14304
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14304 = some suffix14311 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 2713464932363410130, 0, 2902895422196075606, 0, 2308851280033385750] ++ tail) = some tail from by
      intro tail
      rfl) suffix14311
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix14311 = some suffix14320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([3037660364759399822, 3100930661130849234, 2497722548494540238, 2641598777710518270, 0, 2804588137228017510, 2371567423591968110, 1867613252817797118, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14320
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_11.v) T1_2 T2_11 L3 L4 L5 suffix0 = some suffix14320 := by
  have h12 : allH [] run_root suffix14320 = some suffix14320 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
