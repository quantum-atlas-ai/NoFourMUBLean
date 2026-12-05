import MUB6Joint.FirstArithmetic.Parts.Slab02_01.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_0_3_b18_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.r suffix2882 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.l.r T4_0.r.l T5_3.l.r ([0, 9, 9, 9, 1370707253106081142, 9, 9, 9, 9, 2425058897492474642, 2533365293953903218, 2200081191903705938, 9, 2009536720164158082, 9, 1685624906768243642, 1938222284316826346, 9, 1587020472060910538, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_8_0_3_b18_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.l suffix2902 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.l ([0, 1227364987713376254, 1488820228134932366, 1, 1354380296377151486, 1, 1425875377878257342, 1, 1, 1, 609862601671356414, 1, 565564988289019902, 21, 484069589126107134, 21, 21, 543, 543, 791252554329247570, 543, 1371690654588215158, 1768192474757344694, 1219390122938920958, 1444904565716709374, 5986937122840490, 543, 6857239984803798, 543, 150204653265215486, 600960602977296150, 160170009051148286, 358662841209196542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_8_0_3_b18_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.r suffix2935 = some suffix2968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.l.r T4_0.r.r T5_3.l.r ([0, 1795205869133319734, 1993478705025994054, 1543782349338488830, 1760113649861824358, 1687172220275027382, 9, 1390624820342648750, 1660832156510604934, 880360165590200214, 1263403602658283078, 736948227539677182, 899341868311556094, 943647848726711982, 9, 610996928236294142, 827354548260523942, 543, 547, 551, 547, 2029515825692167310, 2191742332509326274, 1769252051778260678, 2030425963621109094, 543, 547, 551, 547, 1159732463752240494, 1506729588924664918, 557190883462983678, 1034708963651915390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2968
  | decide +kernel

theorem ok_root_8_0_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_0.r T5_3.l suffix2418 = some suffix2968 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.r T2_1.l T3_8.l T4_0.r T5_3.l suffix2419 = some suffix2968
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2508)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2477)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2473)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2445)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2444)
            · exact ok_root_8_0_3_b18_b0
            · exact ok_root_8_0_3_b18_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2472)
            · exact ok_root_8_0_3_b18_b2
            · exact ok_root_8_0_3_b18_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2475)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2474)
            · exact ok_root_8_0_3_b18_b4
            · exact ok_root_8_0_3_b18_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2476)
            · exact ok_root_8_0_3_b18_b6
            · exact ok_root_8_0_3_b18_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2504)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2479)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2478)
            · exact ok_root_8_0_3_b18_b8
            · exact ok_root_8_0_3_b18_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2503)
            · exact ok_root_8_0_3_b18_b10
            · exact ok_root_8_0_3_b18_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2506)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2505)
            · exact ok_root_8_0_3_b18_b12
            · exact ok_root_8_0_3_b18_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2507)
            · exact ok_root_8_0_3_b18_b14
            · exact ok_root_8_0_3_b18_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2722)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2637)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2571)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2541)
            · exact ok_root_8_0_3_b18_b16
            · exact ok_root_8_0_3_b18_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2604)
            · exact ok_root_8_0_3_b18_b18
            · exact ok_root_8_0_3_b18_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2672)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2664)
            · exact ok_root_8_0_3_b18_b20
            · exact ok_root_8_0_3_b18_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2698)
            · exact ok_root_8_0_3_b18_b22
            · exact ok_root_8_0_3_b18_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2788)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2755)
            · exact ok_root_8_0_3_b18_b24
            · exact ok_root_8_0_3_b18_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2821)
            · exact ok_root_8_0_3_b18_b26
            · exact ok_root_8_0_3_b18_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2902)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2882)
            · exact ok_root_8_0_3_b18_b28
            · exact ok_root_8_0_3_b18_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2935)
            · exact ok_root_8_0_3_b18_b30
            · exact ok_root_8_0_3_b18_b31

theorem ok_root_8_0_3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_0.r T5_3.r suffix2968 = some suffix3083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_0.r T5_3.r ([0, 9, 3245752011597839718, 9, 2479929716036378382, 1939778909312240838, 3939175482265027902, 3799431217982015498, 0, 3827573089244994546, 9, 3381303868109077686, 5, 5, 9, 2985848722879200830, 4611515478585276642, 5, 3998841438523927002, 17, 4611331245702887786, 4611507537022498882, 3809787047011424690, 5, 3620178945407093266, 3692403897140447546, 3566847744457276106, 3566848062343453146, 4133739978968619242, 9, 3119971858521008722, 3210264234429974714, 0, 2740302702379527138, 9, 13, 13, 3415112613714954258, 4068777958848111842, 3699762997185398762, 9, 2974718255004395874, 9, 13, 2828823262546176474, 13, 13, 2352377858886666738, 13, 3573829629738919858, 0, 2723141370273193470, 2867494224659078406, 2552676962552258006, 5, 2344865209465261310, 9, 2210860846849277846, 2391136970907745910, 1704326186535096318, 13, 1597277018246881238, 5, 1578638280740392494, 13, 1264283263884296190, 1390766970915602430, 539, 4223565706681276706, 539, 5, 547, 3146941263842281898, 539, 3129999508180695762, 539, 2974526394736491170, 539, 2822164844784916238, 547, 2479684590031377974, 539, 2246350630510065434, 3345267868924123186, 0, 9, 9, 9, 9, 9, 0, 9, 1976321770966437454, 9, 9, 1106736295349456782, 1354553099419922038, 9, 2570194380818328282, 9, 2526244255355260054, 2661440454214540170, 9, 9, 2201571760302460006, 17, 547, 2029402558814218914, 547, 1724226372015197294, 9, 9, 1390572619310304550, 1615849469371075630, 2534856884554795042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3083
  | decide +kernel

theorem ok_root_8_0_3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_0.l T5_3.l suffix3083 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_0.l T5_3.l ([2875471413449329218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_8_0_3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_0.l T5_3.r suffix3084 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_8_0_3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_0.r T5_3.l suffix3084 = some suffix3093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_0.r T5_3.l ([0, 2605756022835592058, 9, 2246219255310826886, 2516409768091429730, 1722646365218790406, 9, 368126392887287646, 1372531179687750602] ++ tail) = some tail from by
      intro tail
      rfl) suffix3093
  | decide +kernel

theorem ok_root_8_0_3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_0.r T5_3.r suffix3093 = some suffix3096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_0.r T5_3.r ([0, 9, 1868024359577733602] ++ tail) = some tail from by
      intro tail
      rfl) suffix3096
  | decide +kernel

theorem ok_root_8_0_3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_0.l T5_3.l suffix3096 = some suffix3098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_0.l T5_3.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3098
  | decide +kernel

theorem ok_root_8_0_3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_0.l T5_3.r suffix3098 = some suffix3098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3098
  | decide +kernel

theorem ok_root_8_0_3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_0.r T5_3.l suffix3098 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_0.r T5_3.l ([0, 1162059547023192062, 1531724576741339134, 528045709755019262, 717632742528307198, 21, 6890721904881422, 1702368031192075374, 1999606237254011910, 0, 175648500953386830, 184717555932729342, 1, 176804878114811902, 5030581052903214, 5153975018655686, 1, 6072626151501766, 211677366926830998, 175648784429682182, 21, 1, 21, 4934133376380398, 21, 21, 959274359861234634, 995303401441594362, 4616681282203334, 535, 337777786967203054, 283734943198272862, 5390564860382734, 535, 17, 797145155418934090, 49547540724755718, 4546952043842886, 310756404186119122, 265720631007460346, 5074339328691358, 5180055452290230, 0, 392155989062914046, 572572858796978174, 357204104190324734, 528613748992073726, 140490859361153022, 311904910665232382, 114396691739332606, 267791920801468414, 130613054158663310, 13, 5321127611854574, 5453300691939158, 5031087640915526, 13, 21, 5932446807674518, 535, 555, 535, 535, 193663456861421054, 547, 535, 555, 806152577818987362, 815160051733449594, 4635179081477486, 4758641993010582, 211677727234808878, 247838714421607462, 5320998855691478, 5488382052568294, 707362878302190942, 1086228801471298598, 0, 21, 5694711019745102, 21, 21, 4959980389604742, 5100992227409374, 5913811540815302, 6133911057272342, 21, 5703292247645670, 21, 21, 21, 4890049849375822, 21, 21, 21, 0, 5870881451388902, 159257322918252518, 6644431505616846, 96971690732310526, 21, 21, 21, 21, 21, 5294857819504190, 131712632497798710, 551, 6741420293648054, 5923468813622854, 447654455470792030, 6758518617673302, 7066634722791078, 5004613446335590, 5145608221686910, 5808975390485662, 5993899191921838, 21, 5677488016882838, 21, 21, 17, 1215979868897733338, 85576260300311758, 4731833118100458, 21, 5984725913758298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_8_0_3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_0.r T5_3.r suffix3225 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_0.r T5_3.r ([0, 934404311109877758, 2513439596636351090, 0, 13, 673010635089010686, 13, 13, 394174399752941566, 13, 13, 13, 555, 13, 539, 1236013795118218390, 547, 13, 555, 682651582030798134, 13, 329440070284586206, 13, 13, 5686585909546214, 13, 1867098284662290378, 1848361823203588450, 0, 13, 214329343853965310, 744751722885270686, 13, 7155248378334950, 241764890213772822, 880316584557575238, 9, 133501898692415102, 584055358295870750, 13, 6205237033815214, 13, 21, 6803344847342758, 908970656783902562, 122336060471364178, 6442483226003762] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_8_0_3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_0.l T5_3.l suffix3272 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_0.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_8_0_3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_0.l T5_3.r suffix3272 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_8_0_3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_0.r T5_3.l suffix3272 = some suffix3275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_0.r T5_3.l ([0, 21, 7365148372310802] ++ tail) = some tail from by
      intro tail
      rfl) suffix3275
  | decide +kernel

theorem ok_root_8_0_3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_0.r T5_3.r suffix3275 = some suffix3277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_0.r T5_3.r ([0, 8126606496340482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3277
  | decide +kernel

theorem ok_root_8_0_3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_0.v).add T5_3.v) T1_2 T2_1 T3_8 T4_0 T5_3 suffix2399 = some suffix3277 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_1 T3_8 T4_0 T5_3 suffix2400 = some suffix3277
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2401)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2401)
            · exact ok_root_8_0_3_b0
            · exact ok_root_8_0_3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
            · exact ok_root_8_0_3_b2
            · exact ok_root_8_0_3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
            · exact ok_root_8_0_3_b4
            · exact ok_root_8_0_3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
            · exact ok_root_8_0_3_b6
            · exact ok_root_8_0_3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
            · exact ok_root_8_0_3_b8
            · exact ok_root_8_0_3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
            · exact ok_root_8_0_3_b10
            · exact ok_root_8_0_3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
            · exact ok_root_8_0_3_b12
            · exact ok_root_8_0_3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
            · exact ok_root_8_0_3_b14
            · exact ok_root_8_0_3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3096)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3083)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2418)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2416)
            · exact ok_root_8_0_3_b16
            · exact ok_root_8_0_3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2968)
            · exact ok_root_8_0_3_b18
            · exact ok_root_8_0_3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3084)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3084)
            · exact ok_root_8_0_3_b20
            · exact ok_root_8_0_3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3093)
            · exact ok_root_8_0_3_b22
            · exact ok_root_8_0_3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3272)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3098)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3098)
            · exact ok_root_8_0_3_b24
            · exact ok_root_8_0_3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3225)
            · exact ok_root_8_0_3_b26
            · exact ok_root_8_0_3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3272)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3272)
            · exact ok_root_8_0_3_b28
            · exact ok_root_8_0_3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3275)
            · exact ok_root_8_0_3_b30
            · exact ok_root_8_0_3_b31

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix3277 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([0, 3655892891257919146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix2193 = some suffix3279 := by
  have h12 : allH [] run_root_8_0 suffix3279 = some suffix3279 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_1.v).add v.v) T1_2 T2_1 T3_8 T4_1 v

theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix3279 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_1_2 : run_root_8_1 T5_2 suffix3279 = some suffix3290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_2 ([0, 1, 0, 1, 1, 13, 13, 1425354774921318398, 709836312741662718, 647234123155709254, 6528237876145802] ++ tail) = some tail from by
      intro tail
      rfl) suffix3290
  | decide +kernel

theorem ok_root_8_1_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_1.l T5_3.l suffix3291 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_1.l T5_3.l ([1525235994596032510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_1.l T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_1.r T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_1.r T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_1.l T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_1.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_1.l T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_1.r T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_1.r T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_1.l T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_1.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_1.l T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_1.r T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_1.r T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_1.l T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_1.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_1.l T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_1.r T5_3.l suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_1.r T5_3.r suffix3292 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_1_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_1.l T5_3.l suffix3292 = some suffix3401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_1.l T5_3.l ([0, 2335979645205929982, 2651641126615801854, 1, 1534384103338639358, 1, 782823873108156414, 2903726660862517246, 3210376957392854590, 2336572165825638190, 2706659489671462662, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2282397305887792510, 2498649707673295982, 2399632208915602330, 1832503260687368030, 2121015446395166390, 2138845393625029862, 1024983478191529838, 1480111274921565662, 1732699744641227878, 583965008447782910, 800573377189470206, 1264743034394779110, 0, 2120304272447905254, 5, 5, 5, 1742494381258088446, 1976725791253208830, 1877496697374907894, 5, 1273131199161704270, 1570483260973129286, 5, 5, 926591547582365694, 1089007178687340542, 1, 5, 2660832444151765906, 2768945532490488522, 5, 5, 2382233510124461422, 2562369098298170446, 2309973709529553958, 2436057185881430906, 1813562656909434038, 535, 1939931521263606714, 5, 1174671513610100494, 539, 1553026453069634806, 1778241850478435366, 1822824934187998238, 0, 1, 1, 1, 1, 1445281841887969278, 1688845863386456030, 1796932280917360230, 1, 1400466245107847166, 1, 548495071369994238, 648251077673738238, 21, 395416775545122814, 0, 1490257711744073726, 1661658560419282942, 1301036244164333566, 728534327151771646, 881911955467288574, 1, 891384953164611582, 21, 728798355229257726, 1995091110158458502, 2220271464954199406, 2013105414941605262, 17, 1661824857359380310, 17, 738068682479689726, 918705497396543486, 972651267144818470, 1301431923884695046, 566896806111596542, 729413635047313406, 621476091638898686, 17, 738569665642503830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3401
  | decide +kernel

theorem ok_root_8_1_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_1.l T5_3.r suffix3401 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_1.l T5_3.r ([0, 1948891551526559126, 3192266759604280130, 17, 0, 5, 5, 5, 5, 5, 1327865247712681798, 5, 5, 5, 5, 2688435029767363418, 5, 5, 17, 2246137339925502698, 5, 5, 1859395127965916246, 2066587296571857722, 5, 5, 2453466337272404138, 5, 0, 17, 1008294400088375294, 2391408559901842542, 17, 17, 1337566934283353686, 1634804732960955614, 1562632146487614718, 17, 1026818576470777614, 17, 17, 1887006853423290602, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_8_1_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_1.r T5_3.l suffix3444 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_8_1_3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_1.r T5_3.r suffix3444 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_8_1_3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_1.l T5_3.l suffix3444 = some suffix3447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_1.l T5_3.l ([0, 8440587123101510, 342270669001838030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3447
  | decide +kernel

theorem ok_root_8_1_3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_1.l T5_3.r suffix3447 = some suffix3449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_1.l T5_3.r ([0, 1035825775885749042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3449
  | decide +kernel

theorem ok_root_8_1_3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_1.r T5_3.l suffix3449 = some suffix3449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3449
  | decide +kernel

theorem ok_root_8_1_3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_1.r T5_3.r suffix3449 = some suffix3449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3449
  | decide +kernel

theorem ok_root_8_1_3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_1.l T5_3.l suffix3449 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_1.l T5_3.l ([0, 1, 151128897898348542, 21, 0, 1, 1, 1, 21, 1, 21, 5939797965930326, 6221487623356382, 754821153045880278, 1, 6678797609897702, 7610617057853310, 1, 5531612277452198, 1, 21, 5975668413910286, 21, 0, 394129574960955390, 547516008047403006, 1, 5, 151207839095693310, 286571068947824638, 21, 449267531631304606, 1, 6284076659793782, 5, 21, 21, 21, 429973431715372790, 943718134768999806, 1106269195407989990, 1381120842628340758, 7039677681524550, 7488595950714798, 422135468226780798, 818579941653224806, 5703329263955406, 5905896983698942, 6608833308999254, 259065601991908814, 6160549408165166, 6371857310993734, 21, 7136658286206390, 7214836148821766, 574994333904673870, 0, 21, 21, 6969016461110894, 21, 21, 21, 0, 21, 106620537275551742, 21, 21, 7294660554092222, 7681937368993542, 8054999209180982, 8486196485373830, 21, 7787369656381142, 21, 21, 21, 6697131844553974, 21, 21, 21, 7905672113871858, 5641382934694990, 6002327699303242, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_8_1_3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_1.l T5_3.r suffix3535 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_1.l T5_3.r ([0, 583976152641576566, 0, 5, 5, 5, 403946318659436542, 485314800272818174, 5, 6495414644064206, 6811841578708726, 1317763271410850886, 5, 5, 5, 485178165367414358, 944708102106651838, 1133920005088353398, 5, 6152505289629214, 267704459948203358, 5, 5, 6627184333589830, 6917738694671654, 7427135388179910, 241834334124776734, 1372334829453973586, 1070557718995016234, 5, 0, 214970982623805438, 8152837171912510, 8707364295540526, 395927885929520750, 765258377000394038, 8170248361946894, 8619127842483982, 8811839933185886, 17, 6934823681199350, 7207725676489942, 21, 7849398638312766, 21, 21, 21, 21, 27021200304093218, 8416317887920810, 170959767454357738, 6451306425264634, 7005898430486618, 7163395124468242, 7075360111683882, 7533053217400802, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_8_1_3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_1.r T5_3.l suffix3592 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_8_1_3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_1.r T5_3.r suffix3592 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_1.r T5_3.r ([8267313438578578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_8_1_3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_1.l T5_3.l suffix3593 = some suffix3595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_1.l T5_3.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3595
  | decide +kernel

theorem ok_root_8_1_3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_1.l T5_3.r suffix3595 = some suffix3597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_1.l T5_3.r ([0, 8258012500314594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3597
  | decide +kernel

theorem ok_root_8_1_3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_1.r T5_3.l suffix3597 = some suffix3597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3597
  | decide +kernel

theorem ok_root_8_1_3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_1.r T5_3.r suffix3597 = some suffix3597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3597
  | decide +kernel

theorem ok_root_8_1_3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_1.v).add T5_3.v) T1_2 T2_1 T3_8 T4_1 T5_3 suffix3290 = some suffix3597 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_1 T3_8 T4_1 T5_3 suffix3291 = some suffix3597
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b0
            · exact ok_root_8_1_3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b2
            · exact ok_root_8_1_3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b4
            · exact ok_root_8_1_3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b6
            · exact ok_root_8_1_3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b8
            · exact ok_root_8_1_3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b10
            · exact ok_root_8_1_3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b12
            · exact ok_root_8_1_3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_8_1_3_b14
            · exact ok_root_8_1_3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3449)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3444)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3401)
            · exact ok_root_8_1_3_b16
            · exact ok_root_8_1_3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3444)
            · exact ok_root_8_1_3_b18
            · exact ok_root_8_1_3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3449)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3447)
            · exact ok_root_8_1_3_b20
            · exact ok_root_8_1_3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3449)
            · exact ok_root_8_1_3_b22
            · exact ok_root_8_1_3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3593)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3592)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3535)
            · exact ok_root_8_1_3_b24
            · exact ok_root_8_1_3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3592)
            · exact ok_root_8_1_3_b26
            · exact ok_root_8_1_3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3597)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3595)
            · exact ok_root_8_1_3_b28
            · exact ok_root_8_1_3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3597)
            · exact ok_root_8_1_3_b30
            · exact ok_root_8_1_3_b31

theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix3597 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_4 ([0, 2498766658433193730, 216137450769093486, 8795051645625442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_01
