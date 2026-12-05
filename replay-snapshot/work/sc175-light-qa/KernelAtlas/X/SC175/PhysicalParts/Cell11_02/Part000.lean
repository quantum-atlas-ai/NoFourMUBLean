import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_2.v).add v.v) T1_11 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7488080161689078, 7707544585317734, 0, 21, 1025475803973472254, 125085638035378174] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7966521987108310, 6594270571700214, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1715198562078727050, 1246586706761341714, 1228348008332426146] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix12 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 7496652422532254, 0, 1966841590365329978, 1615217772331063970, 1822594461078498114, 1164884197923609378, 1309910493388863050, 7886297342573106, 7495137466120666, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix25 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 7013358788312726, 6925285490477658, 942742104386313278, 6274710281087314, 0, 2801246021948381714, 0, 5869934801111586, 274727123031300338, 0, 0, 7689916790550198, 21, 6371131731053258, 21, 5574767841971082, 6239387460425994, 0, 7241779920288814, 499905910332087218, 5658733836794154, 157984886039247186, 1756410739428977418, 0, 923711465228478186, 21, 1495202089933629146, 4520178108495202, 0, 1999604964379068170, 977288424450356714, 17, 17, 0, 21, 0, 6169164577658954, 5869892283750274, 256712424025749266, 371071088236426922, 0, 0, 1705236988463012290, 1669111434798904954, 7591233614207106, 7240206096774434, 7162024470112386, 7012757109770162, 0, 7196702547225202, 7056806411184426, 21, 1290379098233650146, 7276829807811458, 7145196665694658] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix82 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1054795615152859150, 258068572564112526, 2585328909520206178, 2639116658692676330, 2603087819243752122, 0, 0, 2404929529642470354, 2431951273678490538, 0, 1956640292798353414, 6485043965789546, 6335974367293830, 1353317002767147014, 9, 6854728250386522, 6793473410213570, 7171276524010386, 7057338848176602] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix101 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2774224647157300138, 17, 2621102372245687454, 2495001461511060750, 2630109450721668438, 0, 3859591711543070318, 2819322640326930430, 0, 4608353915171859346, 21, 3949663498713212954, 17, 3646097105944463426, 21, 3099574323756146694] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix117 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 2882311471761501926, 3134513187637063598, 3215577745444376286, 3278628418796670734, 3413736146463108718, 17, 2918340277345341046, 2972383340245396974, 17, 3035433884970946014, 3143520134868102542, 3940656685173653302, 0, 0, 9, 3706470129817653014, 9, 3841578144634826382, 9, 3161649125945323214, 3314656937146101238, 3305650067891056262, 3431750561993420190, 3895876409421425894, 0, 3742498593359326550, 21, 4249806332133120546, 4608200346216126282, 4454067086970029114, 0, 0, 0, 21, 21, 4292807944608800774, 3755041159020970910, 3898694629522629698, 4302530638916199110, 3451932581285265414, 0, 0, 2731638776326914054, 2641303060162592774, 2244371467891187718, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add v.v) T1_11 T2_2 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix168 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix168 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix168 = some suffix173 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 3107491625242979710, 3314657054153649478, 3842386983573789822, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix173
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix173 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 3332671863282306614, 3553347919641251174, 9, 3967872684210973958, 3868978596908764558, 0, 3949664425619324286, 4607260244652879014, 4373653894346054878, 3493273170062874946, 3762962060736993194, 4554866361607656222, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix187 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 9, 0, 4608355039593826634, 4599752829758024290, 3889774169927194842, 4240492571131909626, 4059900981789417478] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix195 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([3290752840681096850, 3547290996753057194] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix197 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([2931242560220128850, 3174832369147515922] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix199 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 2444640964974602474] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix201 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([1760005861095041618, 0, 0, 3731312784885911558, 3164353603023785990, 4610626661626716210, 3317993172541240402, 2696462109292355590, 2580278011479691270, 0, 2165471804267665098] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_9.v).add v.v) T1_11 T2_2 T3_8 T4_9 v

theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix212 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix212 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix212 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix212 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_4 ([4393615320049553414] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix213 = some suffix234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_5 ([0, 2938971073055580166, 2965834487467589638, 0, 1, 2867334918954696710, 3029719137247748102, 1, 3461861665461682182, 0, 2642181790048288774, 2299970452971819014, 2750597760159617030, 2300075757004657246, 3002214209575206918, 2785980430746247174, 3254670317470556166, 2921334384189993174, 3199713555861372934, 3727046840376410118, 3753778760136409094] ++ tail) = some tail from by
      intro tail
      rfl) suffix234
  | decide +kernel

theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_6.l suffix235 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_6.l ([0, 1, 1, 2758703993913368582, 1, 3254266228061937670, 2804056177567260678, 0, 447, 447, 447, 447, 323, 323, 447, 447, 447, 447, 447, 447, 323, 323, 447, 323, 447, 447, 447, 447, 447, 447, 403, 447, 447, 447, 447, 447, 323, 447, 447, 1, 1, 1, 2516054508206202886, 1, 3699902053358915590, 1, 3434014346398449670, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_6.r suffix283 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_9.l T5_6.r ([0, 3388812021804380166, 2893153026354450438, 3807628627638481022, 3271076075081013026, 0, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 0, 447, 447, 447, 447, 447, 447, 2522691879316671902, 447, 447, 447, 2335691178569932806, 2921290212261965830, 2929840313948172918, 0, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 2137075941917061566, 4293137632847597574, 3932018791491303098, 3110071815128551430, 3370541858018029998] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_6.l suffix363 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_6.l ([0, 1, 2362273449010970630, 2128323780695113734, 1776656788949188614, 2524789492936359942, 0, 447, 447, 447, 447, 403, 447, 403, 403, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 403, 403, 403, 403, 447, 447, 447, 447, 403, 447, 403, 403, 2101416618341040134, 0, 447, 447, 403, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 403, 403, 403, 403, 447, 447, 403, 403, 447, 447, 1, 1, 2119773372314378246, 1, 1552381980716949510, 1, 2875393050155581446, 2514859446818078726, 2920841964987441158, 0, 447, 447, 403, 447, 403, 403, 403, 403, 447, 447, 447, 447, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 2650477021021986822, 0, 447, 447, 403, 403, 403, 403, 447, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 1, 2614887418245218310, 1, 2227534368327303174] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_6.r suffix485 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_9.r T5_6.r ([0, 2154343498557038998, 1973535407453685530, 1586881149884400754, 0, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 403, 447, 447, 447, 447, 447, 447, 447, 447, 447, 1252312718602401338, 0, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 403, 447, 447, 447, 447, 447, 447, 447, 447, 447, 950800478922254150, 1759230997782077446, 0, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 0, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 176986187048513978, 50436795786540250, 3144567433141981190, 0, 447, 447, 447, 447, 403, 447, 403, 447, 447, 447, 447, 447, 447, 447, 403, 447, 403, 447, 403, 447, 447, 447, 403, 447, 0, 447, 447, 447, 447, 0, 447, 403, 447, 403, 447, 447, 403, 447, 403, 447, 403, 403, 403, 403, 447, 403, 447, 2422945100744648986, 0, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 0, 447, 447, 447, 447, 0, 447, 447, 447, 447, 447, 447, 447, 447, 1496439721221178286] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_8_9_6_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l suffix673 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l ([3191549638723805190] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_8_9_6_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r suffix674 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_8_9_6_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l suffix701 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l ([0, 323, 323, 447, 323, 323, 323, 447, 323, 323, 323, 447, 323, 323, 323, 447, 323, 447, 323, 403, 403, 1, 323, 403, 323, 323, 447, 447, 1, 323, 1, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_8_9_6_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r suffix733 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_9_6_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l ([3453039149176201222] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_8_9_6_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r suffix767 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_9_6_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l suffix792 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l ([0, 323, 323, 1063, 323, 323, 1063, 323, 323, 323, 323, 323, 323, 323, 1063, 323, 1063, 323, 323, 1063, 323, 323, 2687634286389190662, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_8_9_6_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r suffix818 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r ([0, 323, 19, 323, 19, 323, 19, 19, 19, 323, 323, 323, 19, 323, 19, 323, 19, 323, 323, 323, 19, 323, 19, 323, 19, 323, 323, 323, 323, 323, 323, 323, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_8_9_6_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l suffix851 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_8_9_6_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r ([2930534425696149510] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_8_9_6_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l suffix853 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l ([2615291695060893702] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_8_9_6_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r suffix854 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 447, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_8_9_6_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l ([2939708407590395910] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_8_9_6_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r ([3083942003234217990] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_8_9_6_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l ([2687555602340708358] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_8_9_6_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r suffix889 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 19, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_8_9_6_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l suffix922 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.l ([3583195049253249030] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_8_9_6_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.l.r ([4177414580281552902] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_8_9_6_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l suffix924 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.l ([3362431243653677062] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_8_9_6_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r suffix925 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.l.r ([0, 447, 447, 403, 403, 323, 323, 403, 323, 447, 323, 403, 403, 323, 323, 323, 323, 4249075886151283462, 403, 403, 3943244528222605862, 4131973499704603614, 403, 403, 447, 403, 403, 1, 3925265314076824094, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_8_9_6_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l suffix956 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.l ([3925669934733004934] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_8_9_6_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r suffix957 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.l T5_6.l.r ([3988333300727272214] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_8_9_6_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l suffix958 = some suffix959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.l ([3745482596585824262] ++ tail) = some tail from by
      intro tail
      rfl) suffix959
  | decide +kernel

theorem ok_root_8_9_6_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r suffix959 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.l T3_8.r.r T4_9.l.r T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 19, 323, 323, 323, 323, 323, 323, 323, 323, 3862126958304637718, 4023895904707114138, 403, 403, 1063, 1063, 403, 403, 3709365211106611598, 323, 403, 323, 1063, 323, 403, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_8_9_6_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l suffix992 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_8_9_6_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r suffix992 = some suffix993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.l T5_6.l.r ([3371710627485585414] ++ tail) = some tail from by
      intro tail
      rfl) suffix993
  | decide +kernel

theorem ok_root_8_9_6_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l suffix993 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_8_9_6_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.l T4_9.l.r T5_6.l.r ([3083436764974202886] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_8_9_6_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l suffix995 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_8_9_6_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.l T5_6.l.r ([3682713074968891398] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_8_9_6_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.l ([3110713037521592326] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_8_9_6_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r suffix997 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_2.l.r T3_8.r.r T4_9.l.r T5_6.l.r ([3335883823147442182] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_9.l T5_6.l suffix672 = some suffix998 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_2.l T3_8.r T4_9.l T5_6.l suffix673 = some suffix998
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_8_9_6_b4_b0
            · exact ok_root_8_9_6_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
            · exact ok_root_8_9_6_b4_b2
            · exact ok_root_8_9_6_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_8_9_6_b4_b4
            · exact ok_root_8_9_6_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_8_9_6_b4_b6
            · exact ok_root_8_9_6_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_8_9_6_b4_b8
            · exact ok_root_8_9_6_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_8_9_6_b4_b10
            · exact ok_root_8_9_6_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_8_9_6_b4_b12
            · exact ok_root_8_9_6_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
            · exact ok_root_8_9_6_b4_b14
            · exact ok_root_8_9_6_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
            · exact ok_root_8_9_6_b4_b16
            · exact ok_root_8_9_6_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
            · exact ok_root_8_9_6_b4_b18
            · exact ok_root_8_9_6_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
            · exact ok_root_8_9_6_b4_b20
            · exact ok_root_8_9_6_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix959)
            · exact ok_root_8_9_6_b4_b22
            · exact ok_root_8_9_6_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
            · exact ok_root_8_9_6_b4_b24
            · exact ok_root_8_9_6_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_9_6_b4_b26
            · exact ok_root_8_9_6_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
            · exact ok_root_8_9_6_b4_b28
            · exact ok_root_8_9_6_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_8_9_6_b4_b30
            · exact ok_root_8_9_6_b4_b31

theorem ok_root_8_9_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l suffix999 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_8_9_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r ([3262253095563434170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_8_9_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l suffix1028 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l ([0, 323, 323, 323, 323, 323, 323, 19, 19, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_8_9_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r suffix1061 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r ([0, 3279251794436537590, 3036048841803595214, 447, 2729672589603278502, 323, 9, 323, 2720744477876285134, 323, 2973200679850663166, 447, 2540741359118970366, 323, 2955256564185963854, 323, 2540811624783883854, 3986069863645543486, 447, 3287889678043332134, 323, 3544823022646312318, 447, 3278970353819434574, 447, 3689034761587285062, 447, 3297081440632929582, 323, 3662074650574830742, 323, 3288144507043110278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_8_9_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.l suffix1093 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.l ([0, 323, 323, 323, 323, 323, 323, 19, 19, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_8_9_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.r suffix1123 = some suffix1124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.l T5_6.r.r ([3208455726783035930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1124
  | decide +kernel

theorem ok_root_8_9_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.l suffix1124 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 323, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_8_9_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.r suffix1157 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_8.r.r T4_9.l.r T5_6.r.r ([0, 19, 9, 19, 19, 19, 19, 19, 19, 19, 323, 19, 19, 19, 19, 19, 19, 19, 9, 19, 19, 19, 19, 19, 19, 323, 323, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

theorem ok_root_8_9_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.l suffix1190 = some suffix1214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.l ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1214
  | decide +kernel

theorem ok_root_8_9_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.r suffix1214 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.l T5_6.r.r ([2974954796387136690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_8_9_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.l suffix1215 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.l ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_8_9_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.r suffix1248 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.l T4_9.l.r T5_6.r.r ([0, 323, 2883449641619610506, 447, 2225858932779285686, 323, 323, 323, 2243925961817943366, 3065316674333831566, 2739941203574175882, 447, 1614095314534668786, 323, 2739967394284673402, 323, 1033574517827434058, 447, 447, 447, 323, 3842526035128089290, 323, 815, 3916135363810161110, 447, 815, 323, 3690164171204196194, 323, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_8_9_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.l suffix1279 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.l ([3372963815023964446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_8_9_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.r suffix1280 = some suffix1281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.l T5_6.r.r ([2966131632093787890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1281
  | decide +kernel

theorem ok_root_8_9_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.l suffix1281 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.l ([0, 323, 323, 19, 19, 19, 19, 19, 19, 323, 323, 323, 323, 323, 323, 323, 19, 323, 323, 323, 19, 323, 19, 19, 19, 323, 323, 323, 323, 323, 323, 323, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_8_9_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.r suffix1314 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_8.r.r T4_9.l.r T5_6.r.r ([0, 323, 323, 19, 323, 19, 323, 19, 19, 323, 323, 323, 323, 323, 323, 19, 323, 323, 323, 19, 323, 19, 323, 19, 19, 323, 323, 323, 323, 323, 323, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_8_9_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l suffix1347 = some suffix1348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.l ([4365897269128459158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1348
  | decide +kernel

theorem ok_root_8_9_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r suffix1348 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.l T5_6.r.r ([4050030151948302338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_8_9_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l suffix1349 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.l ([0, 447, 447, 403, 447, 323, 323, 323, 447, 323, 447, 447, 447, 323, 323, 323, 323, 4500705718700954938, 403, 447, 4365659302539285970, 4608268793188161562, 403, 4607961239044135130, 447, 447, 447, 4104987086295700454, 4329665689858872802, 403, 447] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_8_9_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r suffix1380 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_2.l.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.r T2_2.l.l T3_8.r.l T4_9.l.r T5_6.r.r ([0, 447, 4454487410989857674, 4319001683888536798, 3841691007527149014, 4410005345766733954, 447, 4075930672651132022, 323, 4292445879748524970, 447, 4067002509384555726, 4607381048504851338, 447, 4571985175549835490, 4481394625294105482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
