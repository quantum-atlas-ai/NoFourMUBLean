import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_05.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_5 : run_root_7 T4_5 suffix5753 = some suffix5758 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([2299738527570046478, 989323982699085822, 7091973061594622, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5758
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix5758 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([2146387441192906038, 1579162586914917854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix5760 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix5760 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix5760 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix5760 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix5760 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3418 = some suffix5760 := by
  have h12 : allH [] run_root_7 suffix5760 = some suffix5760 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix5760 = some suffix5915 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 1, 2515623860928258054, 0, 3137888116172857350, 3245863885804430370, 3002539243796070406, 3502864309478793222, 0, 0, 2741949521010728966, 2606490594371198982, 2282293354737762310, 2750763699955548166, 2390581712504430598, 2687651869934993414, 0, 1931373370047774726, 0, 2931249629198868654, 2445204407040425990, 2625347902500446662, 2940134241371095046, 2534960324044169222, 3111367225989284078, 2733496235634286598, 2904105478720241670, 3084354424292852054, 0, 2003791226260897798, 2139118679496724742, 2471901257805766662, 2697546629356281918, 3461728804876280814, 3529415179648762278, 0, 1, 2408266772628135942, 2768637695858212870, 2498501226750976006, 1, 2723544653795328006, 1, 1, 2588450262865559558, 1, 1, 0, 2102088312412741638, 2156342408191221766, 9, 2444361471767740422, 1, 2327320984465014790, 1967174190093197318, 1, 2543313291893915654, 2264143312646053894, 0, 2921926809683591174, 2615805579882143750, 3129320515653632006, 2778224952474140678, 2714726364541394950, 2489652185472532486, 2588889406469029894, 3183073594412785670, 2894896467349168134, 13, 3147405205631393798, 2912787999628484614, 2687705110391013382, 3084100290884870150, 2823041445652897798, 1, 1, 2651790490900062214, 3110884496957022214, 2894747272944312326, 3102158635499700230, 1, 2831881433048358918, 0, 2228690007253868550, 1643565739422502918, 2328173424558313478, 1769745427546100150, 2210587621851734022, 2282847277130555398, 2561736142145372166, 9, 2751282571195572230, 2229050501491069094, 2552948596166778886, 2399624671731712006, 1976533130282700806, 2490013049034829830, 2021947195657326710, 2336538997986770950, 2408772325090910214, 2651623682851127302, 2327496966722953222, 2814069508138221574, 2427024450408493062, 2516559683026468870, 9, 2615823309490241542, 2336785211516469254, 1, 2804631634972573702, 2660604700010201094, 3056239700976181254, 0, 3628644230770892806, 0, 2840747929166176262, 3129399689189621766, 2706255581686001670, 2858617535578750982, 2597435661067264006, 3093125176839962630, 2778005784562360326, 0, 2299750430169624582, 2579412913609511654, 3272650451165868054, 0, 0, 3137803883147470562, 3066322674633414386, 3407835143120987978, 3800470745802256966, 3318384508180370390, 3282161659874908154, 3084417418903949318, 3583563489250870498, 4034429451629851318, 3574679435490228258, 0, 2705354900493047490, 3200724093544437122, 3146645258066991266, 3236531230787971802, 3020333198652480490, 0, 0, 2163260758341234694, 1, 0, 0, 21, 0, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5915
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix5915 = some suffix5942 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2183293207224737798, 0, 7592663212881802, 7865548154181314, 7698319291151954, 0, 7698937724376234, 7822074285904970, 0, 0, 0, 21, 7339104928077010, 7181131769787110, 7734603032416814, 7752315377045862, 457919013234266118, 673915924976848902, 21, 7311832447809002, 7092436928664526, 0, 187808356537200846, 961829667516051462, 6511989488522126, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5942
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix5942 = some suffix5966 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 0, 3539016165850365958, 0, 0, 1336510735160152070, 0, 1246364439435202566, 1777297189621501958, 16972602174075782, 511925539426979846, 0, 1795759201016393734, 0, 1, 1434012299822534662, 2578480148423806982, 1245975380481414530, 1272408778548965518, 0, 0, 2362255130976165894, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5966
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix5966 = some suffix5971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 2998575204891288014, 13, 3137504815587190242] ++ tail) = some tail from by
      intro tail
      rfl) suffix5971
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_5.v) T1_5 T2_5 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
