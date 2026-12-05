import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_08.Part012

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_5 : run_root T3_5 suffix12729 = some suffix12753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2750712819688669190, 3237550385277689862, 4025068587598357350, 3745044794437715874, 4608504969180243130, 2957746057945358342, 3493903274491453446, 4610351676276629726, 21, 4608329167339914602, 3917100310117163014, 21, 21, 4149884497755422726, 21, 3490296595765830590, 9, 1, 4157691279962144774, 17, 3607389859148670154, 2954368290520803034, 2269821490330425386, 2377907967395673906] ++ tail) = some tail from by
      intro tail
      rfl) suffix12753
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix12753 = some suffix12766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1670314835989032966, 3529993067508335478, 4186802282000097286, 3834773904759578630, 2219357951912386566, 2805300659680641030, 4411674511706554374, 4005427120265412614, 4562154280775115038, 9, 2918339777678402502, 17, 2467980114159482610] ++ tail) = some tail from by
      intro tail
      rfl) suffix12766
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix12766 = some suffix12777 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([8635601002943390, 3301134545435997218, 0, 0, 486386168040525998, 1778918336813773598, 3272377615581241350, 1, 3465126926365319174, 2476987253662143954, 76569524920300906] ++ tail) = some tail from by
      intro tail
      rfl) suffix12777
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix12777 = some suffix12784 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 4176394273684414470, 0, 0, 0, 1864497524411820418] ++ tail) = some tail from by
      intro tail
      rfl) suffix12784
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix12784 = some suffix12799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 4041198130266050566, 3379759769994727430, 0, 0, 0, 1, 0, 3170779134941700102, 2855289399739475306, 1, 3422743116550766598, 2972382697985041858] ++ tail) = some tail from by
      intro tail
      rfl) suffix12799
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix12799 = some suffix12836 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3519784200818234206, 2965895776877387782, 0, 2812438450906284038, 1, 0, 0, 0, 0, 2452581884231090182, 1, 2533348125321019398, 2252938227108851718, 352590817416912902, 789682443399152582, 0, 2686497063896080390, 2515044515500154886, 2317184753396367366, 1794451352620392862, 2362177584250707982, 1, 0, 2695602285407027454, 1, 1, 0, 3197563135048339478, 2289477874470331658, 2604545063227252742, 2848169408606822406, 3090782929117601798, 3296642112378462558, 9, 2442468004888420358, 3063937704046542854, 3499303957969290246] ++ tail) = some tail from by
      intro tail
      rfl) suffix12836
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12836 = some suffix12849 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([9, 9, 9, 1312820654542901478, 0, 2884444452886642694, 573843912090617130, 2947443087463399430, 2865414900009484294, 2910894356613783558, 9, 9, 2162545831203495942] ++ tail) = some tail from by
      intro tail
      rfl) suffix12849
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_8.v) T1_3 T2_8 L3 L4 L5 suffix0 = some suffix12849 := by
  have h12 : allH [] run_root suffix12849 = some suffix12849 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
