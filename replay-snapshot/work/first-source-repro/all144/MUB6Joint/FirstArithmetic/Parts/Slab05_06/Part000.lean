import MUB6Joint.FirstArithmetic.Parts.Slab05_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_6.v).add v.v) T1_5 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 0, 0, 1, 1319333262222319622, 1, 0, 0, 0, 17, 1778700510154866694, 17, 1616790722731835646, 17, 2067150066841982114, 1, 0, 1941050196767789062, 3075787663828065138, 17, 2148214514404811834] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix23 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 4021914156678975494, 0, 4195243797014802862, 1, 2660596615066714118] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix29 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4608449543904187094, 4006101409034200226, 3807450444103759218, 3754165279558725638] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix33 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4185708832254186358] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix34 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1, 3511025551330510234, 3425404786560983046, 3835187801111183366, 3664076399417237510] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix39 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3805549667977756790, 0, 3781857195353777778, 3462493202819324138, 0, 0, 21, 1, 3969961706429177862, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix49 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 0, 0, 3869458226969843522] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_7.v).add v.v) T1_5 T2_6 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix55 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix55 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_7.v).add T4_2.v).add v.v) T1_5 T2_6 T3_7 T4_2 v

theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix55 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix55 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_7_2_2 : run_root_7_2 T5_2 suffix55 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_7_2_3 : run_root_7_2 T5_3 suffix55 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_7_2_4 : run_root_7_2 T5_4 suffix55 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_4 ([0, 4607416773267683634, 3743743440258949126, 3856564041176814150, 3718531513456214022] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_7_2_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_2.l T5_5.l suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_7_2_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_2.l T5_5.r suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_7_2_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_2.r T5_5.l suffix61 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_2.r T5_5.l ([0, 17, 3742497984817063706, 4553143767034464514, 3589374747498121578] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_7_2_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_2.r T5_5.r suffix66 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_2.r T5_5.r ([0, 2999403883125836234] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_7_2_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_2.l T5_5.l suffix68 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_2.l T5_5.l ([3698175499468103686] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_7_2_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_2.l T5_5.r suffix69 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_7_2_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_2.r T5_5.l suffix69 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_2.r T5_5.l ([0, 3499303880693343370, 17, 3026636227691308738, 2485993775715952538, 3081102812204359686, 2675146012467265670, 2261921904843932382, 1684907582795899854, 4607488060977078310, 3886613645754843710, 4103628744934237086, 0, 3152525764141848082, 17, 2630107559372060738, 2314856173665167498, 3107489999964320794, 2720180844192929050, 9, 2044640419604625226, 4147820791883953022, 3571360657938117802, 3625410902376470082, 3026424369153128210, 4346049836412104710, 3643418578519601662, 3625481365996114694, 2882309417602684098, 9, 9, 3062452917055993442, 3895777525401383294, 3508310151700222582, 3324013092681020406, 2981388278575322234, 1, 3126758923561451526, 3010490809493020678, 0, 3008411100471972102, 2549044367783711438, 9, 1639395918894863722, 1, 2270041445517381638, 9, 1198483303661253470, 3644482819632517126, 3396257538545012742, 3189389353193213958, 2567180975922426086, 1, 1, 2577855042563813382, 2090886333617262598, 9, 2729187897545192182, 9, 9, 1, 1, 9, 9, 1, 3458955565844131854, 3108245343096009222, 2765550095880417926, 1, 1, 1, 2477812704539046086, 2730128469932142598] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_7_2_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_2.r T5_5.r suffix142 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_2.r T5_5.r ([0, 17, 1058353578939188426, 3224584783634465874, 0, 17, 17, 1783432079127513034, 17, 3134511914947851658, 2594079453306025890, 2278827908802783242, 3098483435865666446, 2693159727091799202, 2368899772803446266, 2008612240582833866, 17, 17, 17, 2594079341796783466, 17, 2107691912896735194, 2837917704309891078, 2413937645436850374, 0, 2206771062290682898, 1945562455651423490, 1360094015079429714, 1170943114046588674, 1891519483738616182, 1621303621976404750, 851398707184530530, 571964741874128210, 3026426280053125238, 2540037735028437614, 1981590634682192702, 1603288695286559970, 2657966893800222726, 2288100412382285830, 1441599016734150662, 923245757530370486, 17, 9, 17, 1, 9, 9, 3080468882926694710, 5, 2395921198920676166, 2071662472283681914, 1, 1, 2108104591278076262, 1720382045181440534, 1049346735529915158, 17, 2189011140929908958, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_7_2_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_2.l T5_5.l suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_7_2_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_2.l T5_5.r suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_7_2_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_2.r T5_5.l suffix201 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_2.r T5_5.l ([0, 4607811638365251642] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

theorem ok_root_7_2_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_2.r T5_5.r suffix203 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_2.r T5_5.r ([0, 4075764545248642626, 3940655525861960018, 3134512025584945642, 4608537751983921242, 4121257249232304602] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_7_2_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.r T4_2.l T5_5.l suffix209 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_7_2_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.r T4_2.l T5_5.r suffix209 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.r T4_2.l T5_5.r ([3199133330502168582] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_7_2_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.r T4_2.r T5_5.l suffix210 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.r T4_2.r T5_5.l ([0, 4374132290162130950, 4465424590988567070, 0, 4608164177619997246, 4607540054489551358, 4140021925490988242, 4301223636141864050, 4581534405351657478, 4418908311990652934, 4464571369823940958, 4229641520736629070, 21, 4528202305789957094, 4608818773107602350, 21, 4609040174007275574, 4609698442530648470, 4609294208681455926, 3715914211927258322, 4166372035057938566, 3905755683395465878, 3626132825440252662, 4176042072035292110, 21, 4194355855467999686, 1, 1, 3380656421785534470, 0, 1, 3825115279201087494, 3888771209033584646, 1155, 1, 1, 1, 1147, 1, 1, 4312883680808972294, 4141413111501688838, 1, 1, 1, 1, 1, 1, 3771026321652576374, 3473397861280903398, 1, 1, 1, 1, 1, 1, 4032622556841119750, 1, 1, 1, 4610173379402060198, 3493572098699481094, 3995744164762350006, 3118550450601349126, 3362474669213691910] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_7_2_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.r T4_2.r T5_5.r suffix275 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.r T4_2.r T5_5.r ([0, 4283150640470110214, 3499304716397269710, 0, 4156828780682982110, 3526325253849895994, 3616395962655438218, 2981389141011773066, 4211109925956087814, 3607390485254582678, 1167, 1287, 4608200121412866542, 4607514438524613014, 4608172629596033934, 4139218392064193602, 4536543179028541446, 4355867459903418374, 1155, 1287, 3859590827638403886, 3449788924396827954, 3026424785257838066, 3895778254971203838, 3472281955519492638, 3323978753775760230, 2945360241182528538, 4139086888990405198, 3950497542424228898, 3679886208814544002, 4364935330319511558, 4139351115319734358, 3923757754593833518, 3617108836470485678, 0, 17, 2540036824239388466, 17, 3035433547469239110, 17, 2314857246732105122, 1963576716373907066, 4048743033300841134, 17, 3517317650524771642, 2882310558591735370, 4103006637868765190, 3463275803582230950, 1287, 1159, 5, 17, 5, 17, 5, 17, 3278908302695592758, 5, 3181206807224713222, 2955468733444026374, 0, 3617505897463738374, 3351248599969648646, 1143, 1143, 1, 1, 1143, 1143, 3996621723640393734, 3816082266630885382, 1155, 1155, 1, 1, 1155, 1155, 3617118380097302534, 3413964185183088646, 3135206196521202030, 2765471703583683086, 1, 1, 2856489215745470470, 2504720699919167550, 1, 3761629606536949766, 3843058389928112134, 3491351498200182942, 1, 1, 1, 3154122889502584838, 0, 2972383681025994854, 2485994947207303766, 1954569860847022862, 1576267642521801914, 2648907411522670598, 2261008909415739398, 1441529570669645830, 959275206797029862, 3581416077079703558, 3270087551795843078, 1163, 2458973563781066926, 1, 2937502876545789958, 1163, 2063659714259480582, 5, 2368900270667961110, 5, 1, 2098966137394950398, 5, 3581054930871119878, 5, 3117113362740146502, 5, 1, 1, 2856415118441140230, 2477550220972388374, 4392718690827210758, 4211796942637756566, 0, 4608679765513638422, 4609303124274385830, 4608819686924940182, 4609401088057282718, 4609023208186097734, 4609725770388378030, 4609286377903403342, 4609655366714127326, 9, 4610271179191808606, 4610025206213587518, 4383577442225222494, 4149030068489810870, 4473413413174628358, 4455943208639131982, 4185340671088914878, 21, 4609408999312265566, 0, 4608121574409384390, 4481308713826644366, 4392036031696729038, 3887052838437647482, 4509451821789040646, 4265664101020839942, 4491524808483270902, 3878371712911274462, 9, 9, 4609268639126475734, 4563661257541940158, 9, 9, 4528608929885172278, 4401998387830542862, 3887439068178412570, 5, 4328863153602400262, 5, 3878687307724747326, 5, 4320518959334945678, 5, 4608829470810140678, 5, 4410872761707131294, 4104206161312477718, 1, 3298564442563137542, 0, 1, 4177056159593762822, 4411998902106148870, 4222469949562900486, 1, 1, 1, 3664331828618051590, 1, 4610636612063252646, 4538355078262845590, 1, 1, 1, 1, 1, 4222125966400163846, 4068625742206726150, 1, 1, 1, 1, 1, 1, 4447614102331428870, 1, 1, 1, 0, 4005550255775084550, 3779921995990601734, 3870324073069846534, 3536745199511998470, 1, 1, 3407266431026425862, 3028489524481331206, 1, 9, 4339854033577824454, 4177293885111201910, 1, 1, 3988863886075871238, 3727303642025381894, 3915046825689149446, 5, 3833981568574025758, 3450723005418696894, 1, 1, 3424646944511307782, 3153991523171520518, 1, 1, 4303138635219038214, 4104540816440004614, 1, 1, 1, 3672600190503120902, 3472667961611776774, 5, 2802709731108392966, 5, 3663177870601089734, 3279809738107253758, 3181917804391510022, 2839152252638196014] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.l T4_2.l T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.l T4_2.l T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.l T4_2.r T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.l T4_2.r T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.r T4_2.l T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.r T4_2.l T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.r T4_2.r T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.l T3_7.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.r T4_2.r T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.l T3_7.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.l T4_2.l T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.l T4_2.l T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.l T4_2.r T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.l T4_2.r T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.r T4_2.l T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.r T4_2.l T5_5.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.r T4_2.r T5_5.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_5.r T2_6.r T3_7.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_2_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.r T4_2.r T5_5.r suffix521 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_5.r T2_6.r T3_7.r T4_2.r T5_5.r ([2937641711934894382] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_7_2_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_7.v).add T4_2.v).add T5_5.v) T1_5 T2_6 T3_7 T4_2 T5_5 suffix60 = some suffix522 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_6 T3_7 T4_2 T5_5 suffix61 = some suffix522
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix68)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix61)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix61)
            · exact ok_root_7_2_5_b0
            · exact ok_root_7_2_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix66)
            · exact ok_root_7_2_5_b2
            · exact ok_root_7_2_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix69)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix69)
            · exact ok_root_7_2_5_b4
            · exact ok_root_7_2_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix142)
            · exact ok_root_7_2_5_b6
            · exact ok_root_7_2_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix209)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix201)
            · exact ok_root_7_2_5_b8
            · exact ok_root_7_2_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix203)
            · exact ok_root_7_2_5_b10
            · exact ok_root_7_2_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix210)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix209)
            · exact ok_root_7_2_5_b12
            · exact ok_root_7_2_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix275)
            · exact ok_root_7_2_5_b14
            · exact ok_root_7_2_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b16
            · exact ok_root_7_2_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b18
            · exact ok_root_7_2_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b20
            · exact ok_root_7_2_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b22
            · exact ok_root_7_2_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b24
            · exact ok_root_7_2_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b26
            · exact ok_root_7_2_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b28
            · exact ok_root_7_2_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
            · exact ok_root_7_2_5_b30
            · exact ok_root_7_2_5_b31

theorem ok_root_7_2_6 : run_root_7_2 T5_6 suffix522 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_6 ([0, 1130411170667092274, 0, 3323663543319673506, 0, 2161735382330709914, 1405738060892599118, 3625740039645819486, 0, 3805549091274609374, 3296641912584131906, 2702166976997365298, 3940710444921917446, 3233680140022051518, 2531030745208157282, 9, 4174914826448925126, 4094702377460823098, 3589692675877500074, 9, 9, 4167099222056759742, 3544903601367282278, 17, 5, 5, 17, 5, 5, 5, 5, 5, 2252062688056178586, 3090845148175323142, 0, 3482161388392443910, 2981936666295332870, 2251808410116608398, 3162955587901313030, 2532478346134433798, 1928349878928773270, 9, 9, 3888448319495262214, 3360740454461976582, 9, 3380060694651277318, 2911106229771505670, 5, 5, 5, 5, 5, 5, 5, 3734753426869842046, 5, 1, 3415473125901086726, 5, 1766575657006920802, 5, 5, 5, 5, 1306966262563207770, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_2_7 : run_root_7_2 T5_7 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_2_8 : run_root_7_2 T5_8 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_2_9 : run_root_7_2 T5_9 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_2_10 : run_root_7_2 T5_10 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_2_11 : run_root_7_2 T5_11 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix55 = some suffix589 := by
  have h12 : allH [] run_root_7_2 suffix589 = some suffix589 := rfl
  have h11 := prepend (f := run_root_7_2) ok_root_7_2_11 h12
  have h10 := prepend (f := run_root_7_2) ok_root_7_2_10 h11
  have h9 := prepend (f := run_root_7_2) ok_root_7_2_9 h10
  have h8 := prepend (f := run_root_7_2) ok_root_7_2_8 h9
  have h7 := prepend (f := run_root_7_2) ok_root_7_2_7 h8
  have h6 := prepend (f := run_root_7_2) ok_root_7_2_6 h7
  have h5 := prepend (f := run_root_7_2) ok_root_7_2_5 h6
  have h4 := prepend (f := run_root_7_2) ok_root_7_2_4 h5
  have h3 := prepend (f := run_root_7_2) ok_root_7_2_3 h4
  have h2 := prepend (f := run_root_7_2) ok_root_7_2_2 h3
  have h1 := prepend (f := run_root_7_2) ok_root_7_2_1 h2
  have h0 := prepend (f := run_root_7_2) ok_root_7_2_0 h1
  exact h0

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_7.v).add T4_3.v).add v.v) T1_5 T2_6 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix589 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([0, 2515902514325710634, 2597398315409278674] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_7_3_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_3.l T5_5.l suffix593 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_3.l T5_5.l ([0, 2972890333649824910] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_7_3_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_3.l T5_5.r suffix595 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_3.l T5_5.r ([0, 2404927710677093590, 1963575814329519214] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_3_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_3.r T5_5.l suffix598 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.l T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_3_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_3.r T5_5.r suffix598 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_7_3_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_3.l T5_5.l suffix598 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_3.l T5_5.l ([0, 9, 9, 9, 9, 2695246055349676114, 0, 9, 9, 9, 9, 9, 9, 9, 2523093320774715762, 2179966571558247002, 1496364965037952038, 2253057663349897274, 1784107682223003866, 9, 9, 9, 2468179312339802306, 9, 9, 9, 1326415651310979914, 1894458560426533878, 0, 9, 9, 9, 9, 9, 9, 1803102527276922434, 1167, 9, 9, 1263260374081582022, 1171, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 88647033873807706, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_7_3_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_3.l T5_5.r suffix653 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_3.l T5_5.r ([0, 9, 9, 0, 9, 17, 9, 9, 9, 9, 9, 1801445159359109770, 1549244254309558906, 1068044025894677718, 752475993925340414, 1342342228218075490, 1004309000381045186, 654091504493259778, 347530641713892398, 9, 2179747295962667266, 17, 1855488269097891802, 1621301745369446458, 9, 9, 779129404972448514, 6183722104724886, 5833230577097878, 0, 9, 9, 9, 9, 9, 5187998327933010, 9, 21, 869948499136976834, 500293273994180714, 186117747731270402, 5684066991614754, 302992372020770266, 5399078790887122, 6431614454884754, 6185787530488258, 9, 9, 9, 9, 9, 9, 9, 1486492497587541586, 1157431224562317034, 9, 9, 1077061133640053906, 743478643031594338, 9, 9, 5658511333005178, 6950145429072266, 6590192436648362, 1873502427114436690, 1086490244410242298, 626719234965108266, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_3.r T5_5.l suffix722 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_5.l T2_6.l T3_7.r T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_3.r T5_5.r suffix722 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_5.l T2_6.l T3_7.r T4_3.r T5_5.r ([7345706787944986] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_7_3_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_3.l T5_5.l suffix723 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_3.l T5_5.l ([0, 3136396507614800514] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_7_3_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_3.l T5_5.r suffix725 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_3.l T5_5.r ([0, 3054298173317016790, 2431949315803192830, 2037738100904103070, 1280324122956799950, 3307876339749640970, 3207847426647916022, 2055989992768159142] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_7_3_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_3.r T5_5.l suffix733 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.l T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_7_3_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_3.r T5_5.r suffix733 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_5.l T2_6.r T3_7.l T4_3.r T5_5.r ([1624137010630257562] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_7_3_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.r T4_3.l T5_5.l suffix734 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_5.l T2_6.r T3_7.r T4_3.l T5_5.l ([0, 13, 0, 13, 2901611193195255962, 13, 2947474022103754442, 1167, 13, 1794596498326686274, 3433836392817530722, 3475037292516541890, 1155, 2452702585261099258, 13, 13, 2847444852604147242, 13, 3334563687313298762, 13, 2615628218667647982, 0, 2785845812967625858, 1155, 1840309793637140634, 1167, 2426406665964744806, 1147, 1327493172580575018, 287126474856597434, 3538685821566587758, 1155, 13, 2588734164402312846, 3462929633504292870, 1147, 2219716071318488578, 1697492028690834970, 2884230113488655466, 2658540062098060286, 1830431781442394074, 2713471559808299406, 2325749176819773950, 9, 1353402064897177170, 13, 3352912337391432438, 13, 3380681602995327198, 3200265248271495254, 13, 2164665723475359074, 1309540346214885458, 4141785541549061750, 3868328203770602238, 1985291395831572458, 13, 2362533836186514294, 13, 2750397557195322294] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_7_3_5_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.l suffix795 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.l ([0, 2630467228180052338, 2116697132763707874, 1721747256059612106, 1004817296850779566, 1167, 1167, 1132048384101706650, 392820844217367734, 3406313417784965050, 3198299158138058850, 2407033270340373074, 2028255912811273082, 1155, 1175, 1167, 1167, 2792526445996390370, 2440956082579675202, 13, 1693771282580749034, 2558603457460172378, 2161821098717476570, 1766660107199314282, 1180448972209019458, 3279825600511809242, 3081152971984074522, 2325132848588732834, 3262013580903445778, 2910297978948285834, 2379835750992959578, 2037069598351399130] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_7_3_5_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.r suffix827 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.r ([0, 1756409922648775162, 1504208815920306682, 526952724411260414, 436855120747150654, 1287, 977288046325102930, 5081079445773542, 4976187527810142, 1151, 2035633193427237226, 1333843951559064942, 616998242151644766, 1151, 1151, 1151, 1151, 2134711964922345610, 1333070454457080642, 17, 1828467422382471026, 5, 824304691977157266, 626006227896834722, 2747447310412674954, 5, 1955120806484769410, 1549331222767860458, 2522522763659310610, 2107717115925493402, 1541062620398745994, 1067675104781007378] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_7_3_5_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.l suffix859 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.l ([0, 13, 582415715574582926, 664236972699127102, 6307142116748894, 6764573061721742, 1425266144136989894, 1470909070753475514, 835672825131658550, 511651146556222998, 13, 708393359948192822, 1461136611687463666] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_7_3_5_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.r suffix872 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.r ([0, 1, 1, 6044045078506926, 5851063473687838, 1, 753789995330870926, 1, 1, 1, 6597326758858454, 6237575868812790, 6993236743171822, 1, 257624825746816198, 5133559651425486, 1406468893680499718, 770788445550050686, 852693265516321814, 5352585670008206, 564964266616102190, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_7_3_5_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.l T5_5.r.l suffix894 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.l T5_5.r.l ([0, 1143, 1143, 1167, 1167, 1143, 1143, 1171, 1171, 1155, 1155, 1155, 1167, 1155, 1155, 1155, 1175, 2252754927883383938, 1810918976402748706, 1253452060137609298, 717000886911318250, 1892946812831003294, 1433109644112294742, 600826170493089434, 177022394274002778, 3073258607244997398, 1287, 2109927636707333930, 1167, 2803518090988482798, 1287, 1660051459233633586, 2971] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_7_3_5_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.l T5_5.r.r suffix927 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.l T5_5.r.r ([0, 1163, 139619074349201450, 5860134537104114, 5649466273704674, 1163, 5329358083389122, 6388277748246914, 6142279151020466, 1163, 1159, 1175, 1175, 1163, 1163, 1163, 1163, 1360093379240637898, 1148424660476122794, 365351380149033314, 85838507707816386, 950741231627924498, 481901150124111058, 5582843161458698, 5416206835488906, 1287, 1756771017457399034, 1175, 491566621509286106, 1287, 1369901709396013886, 1287, 5719353982850914] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_7_3_5_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.r T5_5.r.l suffix960 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.r T5_5.r.l ([0, 7116270879640830, 6738863270046870, 7301074514128310, 7011438923345214, 7398475623172938, 7038415487175482, 21, 908469290861579194, 7573589853834590, 13, 7608911622630926, 8510253375646586, 7829535246895978, 8167403316006134, 7750293133626534, 9, 114191094361988050, 9, 6518763594857066, 9, 13, 943512925794237098, 13, 1016221430564682018, 124306394617199130, 13, 7388837717150758] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_7_3_5_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.r T5_5.r.r suffix988 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_5.l.l T2_6.r.l T3_7.r.r T4_3.l.r T5_5.r.r ([0, 6457942201461830, 21, 21, 21, 7046769014197462, 6669125365976174, 7240162784587142, 21, 7337585330678618, 6977366406753090, 21, 5841559080852402, 5675004367756162, 6273069814360690, 21, 21, 6306832737532942, 5999914164526018, 6799568313277742, 6527585063152838, 6773875684940378, 6449068665526890, 7055298987338730, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_06
