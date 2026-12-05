import MUB6Joint.FirstArithmetic.Parts.Slab06_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_5.v).add v.v) T1_6 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 5, 5, 5, 0, 1650827159322752546, 0, 1649841542317209794, 1685676868071586242, 5, 5, 5, 5, 2469522976358266890, 2352394193067833506, 5, 5, 5, 5, 5, 1910333215617317850, 5, 5, 1487171039921174402, 1, 2993948180169056638, 2417604036854947790, 2795453408193027398, 0, 0, 3397007441918799870, 0, 9, 9, 2426017422522134238, 9, 0, 3502095112166576126, 3645479185627140062, 0, 9, 3483834465567214982, 9, 9, 9, 9, 3380286076943224830, 9, 2947606879539244710, 9, 3600681275664666622, 9, 3136476816545279606, 0, 3879543323105484550, 3370417427391536566, 3770590456757215110, 3500714185257647566, 3887297353983213470, 3388756414471950078, 3280335908648747006, 3316065501695123254, 3699170536948879358, 3460137129541533686, 3545322549287632894, 3745289805492871166, 3082671768362880430, 3460172803539423190, 2839670116686614526, 3109357599098449918, 3416561732214022142, 3073743098290122726, 3271223423043252222, 0, 2946380095414296574, 5, 2451868925168024606, 3099027571014565886, 2919520774760071166, 2315665427780018174, 5, 3009236611389317118, 2522364800621461502, 2649631080859630966, 0, 9, 1524647273361103466, 9, 9, 1849249021712289134, 9, 0, 0, 9, 9, 9, 2469663447122123610, 9, 9, 9, 9, 9, 9, 2587055434581261750, 9, 2226486247113432366, 9, 9, 9, 9, 9, 9, 9, 2523416070933159222, 9, 9, 0, 3018908400419994870, 3333557279340363390, 2712347267091659878, 5, 9, 9, 9, 5, 3180730286958239014, 3481798066955026118, 2928190315942558926, 3107867816276000198, 9, 9, 2874783853610548974, 3144528716491636734, 2496270829793312230, 5, 9, 3226205052796149350, 2757963427513908374, 5, 3072617005111254758, 3306306751405400062, 2748098703720971846, 2936871385756073710, 9, 3325011763283066486, 9, 3081641856681770462, 0, 1731258479022119402, 2127108589796457050, 9, 9, 5, 2441986772540848914, 9, 1362015682492890106, 1856980238144109554, 9, 9, 5, 2207896022615587942, 9, 9, 5, 0, 5, 5, 5, 5, 5, 5, 2621769877538470842, 9, 5, 5, 5, 5, 5, 5, 5, 2414735926887447782, 5, 9, 5, 5, 9, 2650334957279591354, 2389082516255291618, 2353000916908235234, 2658937862672784406, 2820521704944000438, 2352183112185584450, 2396818731624823974, 9, 9, 2550877851305540210, 0, 1, 1, 1, 9, 9, 1, 1, 1, 1, 9, 9, 2595622541422264214, 1623030629081808022, 1928923405361347974, 9, 2767322496258882814, 2289941408204569290, 2343879016256953178, 2559849462460775902, 2820424333740629902, 2117951616089840926, 2288758342484491694, 9, 2884213759251193126, 9, 2568759930462682058] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix223 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 5, 5, 5, 5, 5, 5, 5, 5, 0, 2416834636761002718, 0, 2524251915466831058, 2398212724338193634, 5, 5, 2821709110104289950, 2650572324373263062, 5, 5, 9, 2587135450216920650, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 593044761845420038, 0, 5, 5, 5, 5, 0, 0, 0, 9, 9, 9, 2560429944471304626, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix276 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 1, 2911472768023261478, 0, 0, 5, 3117296788726346318, 2945852401724158622, 2911119769847835090, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix290 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3172469577552490926, 2949863081027884970, 0, 0, 0, 13, 3253551670754133954, 3519545522295306250, 3045352547455568618, 2766643941266582534, 4066913198252751410, 0, 13, 3860781678452537666, 3262524803784833546, 3787531716478647598, 4418071277210696698, 3352130715070995418, 3626577388512473486, 0, 3163155711609795794, 2864294924024674546, 2386921733765462818, 3841576395183637718, 0, 3090301710845867906, 3306756517163693506, 2902052906360370994, 3179547094180321538, 2658062128413407786, 3526544682588829458, 2973565280027932810, 2910440506204877598, 3008798616115475446, 2604235519462208954, 3841681749058779130, 0, 2722234591010257626, 0, 2478934786865551754, 0, 3717758094206301562, 0, 0, 4032218222324348778, 9, 4607812696702491026, 3298457608284101082, 3546076871260868614, 3415736535528501774, 0, 4022319054407594430, 4039735645276951502, 1, 3616397967750926446, 0, 3464633664787182642, 3082329201890555386, 3572931556878054110, 9, 3797104248450184474, 3190002356846515994, 4022627775142687542, 3226312886539933218, 3464268437520381890, 3099816291230282206, 2812016905798284238, 1, 1, 3252301202427212382, 2865655670001103994, 3432726945626845430, 3063981393844368254, 3171517385353983354, 3243781927827666066, 3451317543048516518, 3662137022635570658, 0, 9, 0, 9, 9, 2523909837553563234, 9, 9, 3235170526443419402, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix378 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 3197562403296824130, 0, 17, 3125767114703003646, 3805547416219667590, 3598874327073185566, 3368698595362090998, 2711174278726020382, 17, 0, 17, 2648122698239982630, 3296641500417587402, 3089651898177813162, 2864296184844983210, 3440756215246584450, 17, 2603439688014362354, 17, 17, 0, 0, 2658963993253780750, 1, 2180022458217132030, 1, 0, 2406411102976629562, 2297344153706200646, 1803271998104878358, 2099929349510658218, 1900869632927988370, 1981591769542569638, 1140760034132381526, 0, 0, 0, 4481087849133542354, 3500591954783103986, 9, 3967809861733208062, 3806665927183862974, 3044441170267630854, 0, 0, 3742498335420118826, 3378392936847546570, 4363995757531337938, 3387994130078898010, 17, 3332671052172065490, 3742824601289197922, 3688604157184309586, 3770056407638800378, 17, 3314656903782134742, 2946003865272579426, 3778528210333946142, 3234507207642969078, 2909333087155926826, 3386715222490953034, 3296888271115646610, 3405274012442424682, 17, 3464006431218529946, 2891318843289316050, 3287636194005256658, 3350685459447937266, 0, 0, 9, 2856946944623308166, 9, 9, 9, 9, 3500402873954848766, 2001457440002378974, 2784661824692480986, 9, 0, 2649904807715092898, 9, 9, 2649324480323812250, 9, 9, 9, 9, 9, 3206974366792973314, 9, 9, 2469462219314567018, 9, 9, 9, 2387584169669482754, 1956359716459665938, 2712384293970646962, 9, 2919342408602744802, 9, 2963534177665808746, 2433248429463943746, 3126077412232525882, 9, 2235829209730443914, 2820892704218523802, 9, 0, 2675145858150608710, 2010174084719840702, 2964255976664214678, 9, 17, 1, 2271093111727812382, 17, 2576945596962348502, 3413735896350031046, 9, 2278829387991554794, 1640465992825289790, 2756343421683947970, 2145264932326759058, 1215980296352137150, 1919227950363520374, 2360289493589384294, 17, 2595066072574302906, 17, 1911156916540304542, 2766203464004004570, 2289643917293488946, 3081322856575244698, 3000649558141466754, 2891318713698487266, 2397061805280971806, 3008702840864635610, 9, 0, 1452458064344591582, 566554169723703238, 1300823417013915318, 0, 0, 1661094949192880126] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix527 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3172674554386710534, 0, 1, 17, 0, 6222690761945070, 0, 0, 2413937531555753822, 1, 2305851106311458246, 1459878363436339198, 2702168413993700798, 2072882277983210894, 2224786320816606910, 2450511685437058342, 0, 889209383062851334, 1596362330871303478, 9, 8187204482682742, 576342174432194558, 1940053089610083510, 0, 0, 1327394732717870534, 1346212523070771198, 1940545773553524734, 2462196526216702722, 2679094771255205174, 2633785495930281406, 3426072979410650594, 0, 3800439654826849578, 3557042638392260162, 0, 0, 0, 3709439417691963398, 3709580077979787270, 3826744594894585862, 3926074475498393606, 1, 1, 3745864587838718150, 3863208867002351726, 1, 1, 0, 3881557517641371758, 1, 3800642257536061622, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix580 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2559895562470768646, 0, 1, 1, 0, 1, 2260814776078363974, 752479203280277502, 7857549200493838, 333262659226554038, 2774226000803438038, 1550258614392745766, 629499758714711558, 1143911308698861398, 2039942002753150862, 2029983032233519986, 2436155341172383006, 2849603551273199562, 0, 2975769793275107554, 0, 0, 13, 3664927338631819942, 13, 3362389774426357766, 13, 3309169356055368582, 13, 2921213276141969438, 13, 0, 3210380169445381298, 2894706250062139406] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix615 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([793187460640246730, 1792440449829571226] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix617 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 0, 1585786037615183450, 915405002260546526, 5853377948919866, 0, 1288037437669034338] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix626 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([7786813328844402, 8458275974425074, 0, 1451405462342406530, 0, 21, 0, 0, 0, 0, 0, 2082530869691554274, 743101806247141198, 17, 319763660523650390] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_11.v).add v.v) T1_6 T2_5 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix641 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([932524898507553926] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix642 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix642 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix642 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix642 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix642 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([7984983354672202, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix644 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([8774549162092706, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix646 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([2129177885613051382, 2804753014232628646] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix648 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([1098523202508926974, 2561727215368674814] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix650 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([720178037435019254, 2138592353634491838, 0, 5, 5, 0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

noncomputable def run_root_11_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_11.v).add T4_10.v).add v.v) T1_6 T2_5 T3_11 T4_10 v

theorem ok_root_11_10_0 : run_root_11_10 T5_0 suffix658 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_0 ([0, 2828266332043783774, 3315102905877188606, 3395719510767849294, 3081416690407059454] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_1 : run_root_11_10 T5_1 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_2 : run_root_11_10 T5_2 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_3 : run_root_11_10 T5_3 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_4 : run_root_11_10 T5_4 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_5 : run_root_11_10 T5_5 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_6 : run_root_11_10 T5_6 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_7 : run_root_11_10 T5_7 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_8 : run_root_11_10 T5_8 suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_11_10_9 : run_root_11_10 T5_9 suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_9 ([1283111571195338150] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_11_10_10 : run_root_11_10 T5_10 suffix664 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_10 ([0, 5, 1588349075223222986, 2498181198564563706, 1985074833456635326, 5, 2435289720394096110, 2372211997996489990, 1516699866603364350, 1, 2003141643041087486] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_11_10_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.l T4_10.l T5_11.l suffix676 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.l T4_10.l T5_11.l ([0, 5, 5, 5, 2055350486919289966, 5, 5, 5, 0, 5, 5, 5, 1325722714480058286, 5, 5, 5, 2109841209290661670, 5, 5, 5, 5, 5, 5, 5, 1, 1, 5, 5, 1, 1, 1, 1, 5, 5, 5, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_11_10_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.l T4_10.l T5_11.r suffix714 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.l T4_10.l T5_11.r ([0, 2522021696191614814, 3842863541107810302, 3270242961687080958, 3440754666385190766, 3607520889124622334, 2649436465818759166] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_11_10_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.l T4_10.r T5_11.l suffix721 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.l T4_10.r T5_11.l ([0, 1443626906028087938, 1139849277338673150, 1822245757487422090, 0, 1, 897199370532388862, 1, 1, 1561124708387134194, 1685773060672086014, 1060926443548056514, 1252702153736491006, 1, 1, 1, 17, 5, 2279654766915731454, 1, 1900587412926943230, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 916679824649493710, 580999139539922942, 5, 2711869024857522174, 2125706293226958830, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_11_10_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.l T4_10.r T5_11.r suffix768 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.l T4_10.r T5_11.r ([0, 2053647841236127246, 0, 1774423934534774574, 17, 17, 2431992828795564030, 2738193519602785742, 2143719043216805486, 17, 17, 2765215740094549654, 17, 17, 1, 1, 1, 1, 1, 1, 1, 17, 1, 17, 2891316370562895422, 2161734085425974942, 2954367525403537078, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_11_10_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.r T4_10.l T5_11.l suffix799 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.r T4_10.l T5_11.l ([0, 5, 5, 5, 0, 5, 5, 5, 3074112257525817174, 5, 5, 5, 4304121835483856774, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 2993336850263580630, 5, 5, 5, 1, 5, 5, 5, 4060769735275937790, 5, 5, 5, 5, 5, 5, 2785943428029243390, 5, 3281479608327675902, 1, 1, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_11_10_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.r T4_10.l T5_11.r suffix847 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.r T4_10.l T5_11.r ([0, 3852556808993508942, 3824884351508254718, 3599286504300006974, 3870527225956724390, 4058610312597155838, 4347433908847898622, 3109251764077711310, 13, 3406093875924275198, 3654196114378125238] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_11_10_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.r T4_10.r T5_11.l suffix858 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.l T3_11.r T4_10.r T5_11.l ([0, 1836178977299898278, 0, 2762969625858678602, 1231, 1283, 1231, 2750756242124184242, 4609505559346200102, 1271, 1271, 5, 3387966317801480190, 2164290759086316450, 2990809867148234750, 5, 4608968906778038102, 3191568655003425730, 4409856425860460542, 1, 1, 1, 1, 2183275708602653950, 2767682154498682878, 1, 2496956312514875390, 1, 1, 1, 1, 1, 3226636166129561598, 1, 1, 1453171051532918398, 0, 1275, 1239, 6082350761483854, 1179951414997171890, 1275, 1275, 1275, 1275, 1614104679619239334, 2513015173777157830, 950980798873239174, 2152727358349389102, 3163844154879016494, 3886612405684387766, 2505091863545302694, 3080468476716309910, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2958036336080068070, 0, 3881801338102750018, 4609900587777953174, 3701165003358526322, 4231009327389420862, 9, 4483817596422351802, 9, 4141166187879623514, 5, 4609435056348269678, 3952781900003605170, 4392734766142131302, 21, 9, 9, 3120604177609268870, 3443380152629571270, 2985267545629990910, 3379916341084860342, 4079878963068804734, 3781185308580982118, 9, 3816923834102894078, 5, 4033035044059434878, 3691928392720343038, 3924385865872715774, 9, 4276361364871957950, 9, 4203916922794683886, 2434972403564399966, 0, 2925675732847079202, 1271, 2308097012343506226, 1275, 9, 9, 9, 9, 9, 4049977671339301942, 9, 3779256107327388742, 9, 9, 9, 9, 2606310151268118526, 1271, 2146265956352094206, 1898092645040025598, 9, 3726482517016231510, 9, 3451411388083879446, 3218228297797685054, 3653607221561032702, 2803211242983157526, 3333293345169219582, 9, 3897320665190227318, 9, 9, 2596873585486207922, 3379109218359173118, 2227095441630044062, 2819937435601891326, 3344910669060251158, 3888551901110202366, 9, 3253060955015769758, 1, 1, 1, 1, 2480539679506833406, 2911780213242957822, 1966614973355855870, 2497018403603648510, 1, 1, 1, 1, 2921554050870845438, 3226680643926233086, 2479576893105860606, 2865891592368566270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_11_10_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.r T4_10.r T5_11.r suffix1018 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.l T3_11.r T4_10.r T5_11.r ([0, 0, 3297035155938242542, 3305778472419819014, 2918337504118824758, 3026423843678436710, 3779672381282201054, 3599119378139217118, 3769939504068632278, 3607572423357914494, 3643416983844450142, 3431747784296201574, 3143518035050036694, 17, 4409512223734562486, 3994890787370933606, 4093776868304035446, 3724481699350617350, 1, 2747912661033361022, 1, 2621266513658117966, 3000927878291992190, 3063582448956800374, 2892370896091127630, 3009139031078796806, 1, 3044613674656571174, 1, 1, 3387793243347005214, 3342405403487182310, 3315128744442830846, 3323880831440264854, 3544398960824295422, 0, 2531028515985718726, 2765215503360859310, 2260812916359421134, 17, 3404726159865257582, 3314698156767182070, 2936352365772512566, 3026424195371236454, 2801244837057387742, 17, 3526323899542986046, 3404726563944316006, 3125503897963830374, 17, 1, 1, 1, 1, 2693658444400492542, 2918565661128916662, 1, 2693218923360288326, 1, 17, 1, 1, 3116495681204600390, 1, 1, 3008409865572146918, 0, 4077376149103058078, 3806720367225347094, 4139938360371789110, 3860354544193830022, 4248812001736924130, 4356546548670782534, 4031909144112667634, 4608343516533406990, 4607793897823534454, 4202170787534208206, 4581427729021942798, 3343500516682075478, 13, 3316127074954124782, 3288762429822377254, 13, 3600135326073593094, 13, 3689943436228373950, 3545463210560929022, 3707513631759720038, 3572106576124271998, 3888374498368392406, 3951090641281629518, 3752628792904457414, 3671405670083739334, 0, 3941349225790438718, 3670966157344504926, 3463853848924257374, 3387151806533467114, 4221113327603891278, 3941586651767110642, 3842631060114373578, 3671265481886530450, 4193190491384184054, 3841830513308335166, 3697742202785496110, 3544540505050184658, 4319959783718124506, 4076457377929362370, 9, 3806153774473411434, 3252650069445951126, 3261375794038742438, 3063103241215540926, 3107998543307079070, 3599818666448395646, 3500449203987668206, 3500409724086517182, 3432635836393323798, 3688936283012210478, 3562659597804109318, 3333002860022464086, 3287887673531825502, 3995735211097578974, 3797321741315808566, 3707311698940525918, 3572018958275968214, 3553670196402872318, 3598680694188158974, 3526323693996093166, 3062453752195632974, 17, 3995665461062275070, 4031060424432762878, 3607854970687553534, 3661431578719518662, 2739517244947312638, 3027206206221299670, 1, 2693535711515336702, 3199270996241108990, 13, 2847621261489725438, 3099351837652172798, 1, 3242939518565568510, 1, 2909330596535910374, 3424090681279778814, 3500198515675451318, 3108438897113251838, 3270119513923100670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_11_10_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.l T4_10.l T5_11.l suffix1169 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.l T4_10.l T5_11.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_11_10_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.l T4_10.l T5_11.r suffix1170 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.l T4_10.l T5_11.r ([3760511756042038942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_11_10_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.l T4_10.r T5_11.l suffix1171 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.l T4_10.r T5_11.l ([2621551196686974974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_11_10_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.l T4_10.r T5_11.r suffix1172 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.l T4_10.r T5_11.r ([2774223866617466222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_11_10_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.r T4_10.l T5_11.l suffix1173 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.r T4_10.l T5_11.l ([3398223154668117342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_11_10_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.r T4_10.l T5_11.r suffix1174 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.r T4_10.l T5_11.r ([4049796661522182142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_11_10_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.r T4_10.r T5_11.l suffix1175 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_5.r T3_11.r T4_10.r T5_11.l ([0, 3725380820325474302, 3233758530886586366, 4122273146451005438, 3482344459808067230, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_11_10_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.r T4_10.r T5_11.r suffix1186 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_5.r T3_11.r T4_10.r T5_11.r ([3396106860391698430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_11_10_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.l T4_10.l T5_11.l suffix1187 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.l T4_10.l T5_11.l ([2173410572878487470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_11_10_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.l T4_10.l T5_11.r suffix1188 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.l T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_11_10_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.l T4_10.r T5_11.l suffix1188 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.l T4_10.r T5_11.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_11_10_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.l T4_10.r T5_11.r suffix1189 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.l T4_10.r T5_11.r ([2072409047728402430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

theorem ok_root_11_10_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.r T4_10.l T5_11.l suffix1190 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.r T4_10.l T5_11.l ([2867069905005076478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_11_10_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.r T4_10.l T5_11.r suffix1191 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.r T4_10.l T5_11.r ([3145456482571521902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_11_10_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.r T4_10.r T5_11.l suffix1192 = some suffix1204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.l T3_11.r T4_10.r T5_11.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1204
  | decide +kernel

theorem ok_root_11_10_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.r T4_10.r T5_11.r suffix1204 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.l T3_11.r T4_10.r T5_11.r ([0, 1, 1, 13, 1, 13, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_11_10_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.l T4_10.l T5_11.l suffix1215 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.l T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_11_10_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.l T4_10.l T5_11.r suffix1215 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.l T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_11_10_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.l T4_10.r T5_11.l suffix1215 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.l T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_11_10_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.l T4_10.r T5_11.r suffix1215 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.l T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_11_10_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.r T4_10.l T5_11.l suffix1215 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.r T4_10.l T5_11.l ([3281427858290925566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_11_10_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.r T4_10.l T5_11.r suffix1216 = some suffix1217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.r T4_10.l T5_11.r ([3500933101412782078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1217
  | decide +kernel

theorem ok_root_11_10_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.r T4_10.r T5_11.l suffix1217 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_5.r T3_11.r T4_10.r T5_11.l ([2632074131614117886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_11_10_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.r T4_10.r T5_11.r suffix1218 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_5.r T3_11.r T4_10.r T5_11.r ([2982364513496133630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_11_10_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_11.v).add T4_10.v).add T5_11.v) T1_6 T2_5 T3_11 T4_10 T5_11 suffix675 = some suffix1219 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_5 T3_11 T4_10 T5_11 suffix676 = some suffix1219
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1187)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1169)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix799)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix721)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix714)
            · exact ok_root_11_10_11_b0
            · exact ok_root_11_10_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix768)
            · exact ok_root_11_10_11_b2
            · exact ok_root_11_10_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix858)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix847)
            · exact ok_root_11_10_11_b4
            · exact ok_root_11_10_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1018)
            · exact ok_root_11_10_11_b6
            · exact ok_root_11_10_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1173)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1170)
            · exact ok_root_11_10_11_b8
            · exact ok_root_11_10_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1172)
            · exact ok_root_11_10_11_b10
            · exact ok_root_11_10_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1174)
            · exact ok_root_11_10_11_b12
            · exact ok_root_11_10_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1186)
            · exact ok_root_11_10_11_b14
            · exact ok_root_11_10_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1190)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1188)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1188)
            · exact ok_root_11_10_11_b16
            · exact ok_root_11_10_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1189)
            · exact ok_root_11_10_11_b18
            · exact ok_root_11_10_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1192)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1191)
            · exact ok_root_11_10_11_b20
            · exact ok_root_11_10_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1204)
            · exact ok_root_11_10_11_b22
            · exact ok_root_11_10_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
            · exact ok_root_11_10_11_b24
            · exact ok_root_11_10_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
            · exact ok_root_11_10_11_b26
            · exact ok_root_11_10_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1217)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1216)
            · exact ok_root_11_10_11_b28
            · exact ok_root_11_10_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1218)
            · exact ok_root_11_10_11_b30
            · exact ok_root_11_10_11_b31

theorem ok_root_11_10 : run_root_11 T4_10 suffix658 = some suffix1219 := by
  have h12 : allH [] run_root_11_10 suffix1219 = some suffix1219 := rfl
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

theorem ok_root_11_11 : run_root_11 T4_11 suffix1219 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([0, 2747342404040318974, 2603596274107170814, 2711172629191245790, 0, 971180156756209238, 322740395859505150, 0, 99466218143776190, 1882511260112748286, 0, 357881942946451454, 0, 5479492048612582, 1324065070291049726, 356567219534343990, 2107690992088685926, 4600070627597686, 1783432034060663846, 17, 1765419648618753614, 2594079914944167014, 2269820870966508442, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1085462550155361998, 1938996005494500502, 0, 2487801824156617602, 1275, 1811325482692205582, 2567524209106353042, 9, 9, 9, 9, 9, 3423005741580024878, 9, 2936529236170636146, 9, 9, 9, 9, 1596140955791871998, 2414647085690257326, 951405170245812222, 2036213235589316134, 9, 3171818990062272006, 9, 2766306311753694486, 2352112588821684094, 2873645112246664942, 1756797600247201790, 2468251133957635502, 9, 9, 9, 9, 1343975660123962422, 1919525269626944782, 1532476754195451902, 2278828361359957982, 9, 2793258635528248814, 2396387903438552502, 1, 1, 1, 1371603475341316030, 2010154972350898174, 682007572155817790, 1496340338233573150, 1, 1, 2028618907671654158, 2460053311885500414, 1541684901818343094, 2027250608553066358, 0, 2260813164519710470, 17, 1882511148167478718, 2837810013563518774, 3080573011758153534, 2333398583669161278, 5, 17, 3179556025720053686, 3170539833592045214, 2666181265341808110, 1, 1, 1, 2450895888021389310, 2765734110918615038, 2018313306124582638, 2378161175553638262, 1, 2765734673123000318, 2972521745186766846, 2387142411370364750, 17, 1262061554791087262, 1612620891420622526, 2378628686115331862, 2675144484290338646, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 699274045832560190, 1315585317108973430, 1937627260009021438, 2396255069553590270, 1846491035140620006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix641 = some suffix1360 := by
  have h12 : allH [] run_root_11 suffix1360 = some suffix1360 := rfl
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

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_5.v) T1_6 T2_5 L3 L4 L5 suffix0 = some suffix1360 := by
  have h12 : allH [] run_root suffix1360 = some suffix1360 := rfl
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


end MUB6Joint.Seed0Native.Slab06_05
