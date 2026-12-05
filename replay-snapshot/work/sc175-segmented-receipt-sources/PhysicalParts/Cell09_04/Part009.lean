import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_04.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.r T4_0.r T5_1.r suffix9603 = some suffix9663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.r T4_0.r T5_1.r ([0, 3655313220485874818, 3344714379669783794, 4195481293289718710, 3592341990590170226, 3353747967127913930, 3155642360048330210, 0, 215, 215, 659, 215, 659, 659, 659, 659, 3583273218718049214, 659, 659, 215, 215, 659, 215, 659, 659, 659, 659, 659, 3547121276597716234, 659, 21, 659, 659, 659, 659, 3389767968179594642, 3880414036950401822, 3529300391690716118, 4366556506378404374, 3763417203729048382, 3664329215615763562, 13, 4114460480185631678, 3619319607746856034, 3682070935852971706, 3362570448714106482, 3996936173842421442, 3646156487993046610, 3389521677859567554, 3173507225210849090, 3835043892789983170, 3452607257023280946, 3826159735465649474, 3493148449511671122, 4267169537512690930, 3754216490628662522, 3610092506342245978, 13, 4078176596854183442, 3610154079026963962] ++ tail) = some tail from by
      intro tail
      rfl) suffix9663
  | decide +kernel

theorem ok_root_9_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_1.l suffix9663 = some suffix9759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_1.l ([0, 3019172450375047970, 3073716323453311554, 3279889154141330154, 3280381160101780042, 2515147489590385726, 2641704916220910434, 2946965760506862482, 2956420976692173554, 0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 663, 87, 87, 87, 87, 87, 87, 87, 663, 87, 87, 87, 663, 87, 663, 87, 663, 663, 663, 87, 3362025486485526714, 3698534511697467962, 3672176293383895330, 0, 663, 87, 87, 87, 23, 2227619938078653378, 2515006889566149678, 2605412579933166450, 23, 23, 23, 87, 23, 23, 23, 23, 663, 663, 663, 87, 663, 663, 663, 2596326408980536194, 663, 663, 663, 663, 663, 663, 663, 663, 3011043610914568690, 3325127065526606610, 3388748412223494682, 2947123815504681786, 2992546303260498618, 3162909973084642058, 3154271797596134050, 2605131684349221866, 2928977810372434794, 2929320445867989770, 3226285102132632298, 3271804226644326922, 3396973819578030794, 3424443468582230570, 2848290536442305466, 2965823214514617082, 3145062425531784002, 3181495301923936946] ++ tail) = some tail from by
      intro tail
      rfl) suffix9759
  | decide +kernel

theorem ok_root_9_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_1.r suffix9759 = some suffix9760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_1.r ([3452484111938255346] ++ tail) = some tail from by
      intro tail
      rfl) suffix9760
  | decide +kernel

theorem ok_root_9_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_1.l suffix9760 = some suffix9779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_1.l ([0, 3459650861242784490, 3406086597710453338, 5, 3216786231681620810, 5, 5, 5, 3833194372027914834, 3815773083034196346, 3869425316069906882, 3554375669272025810, 3536901612310108690, 3716144925188823754, 3644618988182313506, 3518215128392669906, 3500626911074196042, 3342869283133725450, 3316243097414802074] ++ tail) = some tail from by
      intro tail
      rfl) suffix9779
  | decide +kernel

theorem ok_root_9_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_1.r suffix9779 = some suffix9780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_1.r ([3451975213619616170] ++ tail) = some tail from by
      intro tail
      rfl) suffix9780
  | decide +kernel

theorem ok_root_9_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_1.l suffix9780 = some suffix9797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_1.l ([0, 1858052978129247654, 2074620773183528086, 2532968829001145446, 2587424839941757882, 2263385126782115166, 2534031297341553514, 2911165284008074246, 3010762642609412874, 1354220968876187558, 1894920337951571182, 2398141945781165374, 2569744078979734550, 2425260008829623470, 2578786273829329890, 2875110270466792394, 2920523949261462330] ++ tail) = some tail from by
      intro tail
      rfl) suffix9797
  | decide +kernel

theorem ok_root_9_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_1.r suffix9797 = some suffix9798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_1.r ([3092468820313643778] ++ tail) = some tail from by
      intro tail
      rfl) suffix9798
  | decide +kernel

theorem ok_root_9_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_1.l suffix9798 = some suffix9815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_1.l ([0, 5, 5, 5, 5, 3279985850884037474, 3271488206868060842, 5, 5, 2974057692470975494, 2983539245462854474, 5, 5, 3153981895616764754, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9815
  | decide +kernel

theorem ok_root_9_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_1.r suffix9815 = some suffix9816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_1.r ([3299195671894039114] ++ tail) = some tail from by
      intro tail
      rfl) suffix9816
  | decide +kernel

theorem ok_root_9_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_1.l suffix9816 = some suffix9938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_1.l ([0, 0, 663, 663, 663, 3843304248771696346, 23, 663, 663, 663, 663, 13, 4275060822659094090, 4041471316800124298, 23, 663, 663, 3807486334647113330, 663, 663, 663, 3690155610600699922, 663, 663, 663, 663, 663, 663, 663, 663, 3645848650666366730, 4238737416652970234, 3924439135930587010, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 23, 23, 23, 23, 23, 663, 663, 663, 23, 23, 23, 23, 3272287350185367642, 0, 23, 3600066017277229242, 3860417962364115386, 3824841666129385714, 23, 23, 3590430631508580954, 3617860723914324386, 23, 23, 4211513903860947170, 3986962370722559986, 23, 23, 23, 23, 663, 3464949365498452402, 3563400349261765194, 3581726614154648002, 663, 3217444857022782026, 3360927439021677250, 3379249297286502970, 663, 3609055667295525098, 3779449908881267154, 3806827301979576610, 23, 23, 3554476575502113370, 3590856761235478962, 3681526042050574498, 4329639458875909738, 13, 4607944371739359034, 4194725181669717434, 3617643950936353678, 13, 4365119127145437418, 3960792890175403802, 3581972307901454954, 3474536252203006194, 3698534460149471850, 3735156293653059938, 3172514091675687818, 13, 3415163805024393994, 3492225667683064362, 3870167164673980778, 3510230823456627482, 13, 3752757563343510226, 3717422940623747402] ++ tail) = some tail from by
      intro tail
      rfl) suffix9938
  | decide +kernel

theorem ok_root_9_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_1.r suffix9938 = some suffix9939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_1.r ([3434390547930064954] ++ tail) = some tail from by
      intro tail
      rfl) suffix9939
  | decide +kernel

theorem ok_root_9_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_1.l suffix9939 = some suffix9955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_1.l ([0, 4373256685557389674, 4167009538664552450, 4013478699608316458, 3969167612545439978, 4139175263915219498, 4103805512766724394, 4607601723500984610, 4212379326911838066, 21, 21, 3572407574110149346, 3590883226589076010, 3662598176566680130, 3860417876296997546, 3933042127197444506] ++ tail) = some tail from by
      intro tail
      rfl) suffix9955
  | decide +kernel

theorem ok_root_9_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_1.r suffix9955 = some suffix9956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_1.r ([4240095171779459146] ++ tail) = some tail from by
      intro tail
      rfl) suffix9956
  | decide +kernel

theorem ok_root_9_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_1.l suffix9956 = some suffix10092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_1.l ([0, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 2858193678802721170, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 3135914557575273290, 3163243606513294010, 23, 23, 2883880112707607522, 2911217931994012490, 23, 23, 3333984877279189730, 23, 23, 23, 23, 23, 3407087750778993090, 1903712032667025246, 13, 0, 23, 23, 2595772890339089622, 23, 1, 23, 1, 2236135238587653350, 23, 23, 23, 23, 23, 23, 1, 23, 1, 23, 1, 1, 23, 23, 1, 23, 1, 1, 3074155415139916562, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 13, 4383101955461512810, 3699830247723259986, 2722747038119636898, 13, 3618378638448570366, 3344283371471280498, 2713489917031226534, 13, 3127232410027039658, 3217761099709422298, 1, 2812261850849221726, 2929776945358969746, 3082758105725934782, 13, 3433362517810748314, 3492489086650972730, 13, 13, 3109411126165642342, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10092
  | decide +kernel

theorem ok_root_9_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_1.r suffix10092 = some suffix10093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_1.r ([3263359315004860770] ++ tail) = some tail from by
      intro tail
      rfl) suffix10093
  | decide +kernel

theorem ok_root_9_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_1.l suffix10093 = some suffix10126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_1.l ([0, 3698626818924878554, 3735279327252584906, 3896402924586146450, 3860967219928242610, 3397228605460192154, 3451851540447369866, 3689580260396899058, 3645084597114378794, 4256804548544305706, 4032507814542121074, 4400489200399423970, 4293189299794458778, 3923938277890988818, 3861625917831051626, 4148700874287356514, 4140348207026673994, 3379038542830246706, 3397474630078831250, 3545377317566028530, 3518755529893616250, 3181135168538680210, 3199544858935040762, 5, 5, 3635585194481687314, 3699153893377186346, 3788378046084422354, 3788856909411392018, 3433213370566712186, 3492225701875030698, 3644557389627136762, 3644996687723764314] ++ tail) = some tail from by
      intro tail
      rfl) suffix10126
  | decide +kernel

theorem ok_root_9_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_1.r suffix10126 = some suffix10127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_1.r ([3979211753983809954] ++ tail) = some tail from by
      intro tail
      rfl) suffix10127
  | decide +kernel

theorem ok_root_9_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_0.v).add T5_1.v) T1_9 T2_4 T3_9 T4_0 T5_1 suffix5139 = some suffix10127 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_9 T4_0 T5_1 suffix5140 = some suffix10127
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_9_0_1_b0
            · exact ok_root_9_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6532)
            · exact ok_root_9_0_1_b2
            · exact ok_root_9_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
            · exact ok_root_9_0_1_b4
            · exact ok_root_9_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
            · exact ok_root_9_0_1_b6
            · exact ok_root_9_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_9_0_1_b8
            · exact ok_root_9_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
            · exact ok_root_9_0_1_b10
            · exact ok_root_9_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8989)
            · exact ok_root_9_0_1_b12
            · exact ok_root_9_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_9_0_1_b14
            · exact ok_root_9_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9759)
            · exact ok_root_9_0_1_b16
            · exact ok_root_9_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_9_0_1_b18
            · exact ok_root_9_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9797)
            · exact ok_root_9_0_1_b20
            · exact ok_root_9_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
            · exact ok_root_9_0_1_b22
            · exact ok_root_9_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
            · exact ok_root_9_0_1_b24
            · exact ok_root_9_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_9_0_1_b26
            · exact ok_root_9_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
            · exact ok_root_9_0_1_b28
            · exact ok_root_9_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10126)
            · exact ok_root_9_0_1_b30
            · exact ok_root_9_0_1_b31

theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix10127 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_2 ([0, 3074815061577287042, 3520983694989399162, 2768570286614144906, 3147167324680402738, 3299775140218307674, 3574661843506676486, 3173568797350987346, 3407896715638425002, 3416702172224559250, 3272789088003955090, 3601349189844362890, 3461737601169356794] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_4 : run_root_9_0 T5_4 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix10140 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix10140 = some suffix10141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_11 ([3377706970481684166] ++ tail) = some tail from by
      intro tail
      rfl) suffix10141
  | decide +kernel

theorem ok_root_9_0 : run_root_9 T4_0 suffix3174 = some suffix10141 := by
  have h12 : allH [] run_root_9_0 suffix10141 = some suffix10141 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

theorem ok_root_9_1 : run_root_9 T4_1 suffix10141 = some suffix10228 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 4318959840287644346, 4544878387948166146, 4607717341307882090, 4229309068780510186, 0, 0, 5, 4607945371695166922, 5, 0, 5, 4609030422964835362, 5, 0, 5, 5, 4589175581841250506, 4609894524461057446, 4607410032446118618, 4466421257402849198, 5, 5, 5, 5, 0, 5, 5, 5, 5, 4610619794662646702, 3691509143648933258, 4111309277484815882, 3344943078380951274, 5, 5, 5, 5, 5, 0, 21, 4609698985853931958, 0, 21, 21, 21, 4610012592894490206, 21, 21, 4608094244488452050, 4589552792724576746, 4374298292335417530, 21, 21, 21, 0, 4609452094172209950, 3889517993529811910, 4610693843842172078, 3655427569795466530, 21, 21, 3871450818294629334, 4239752691087439570, 3916196655603062314, 4086893988978849730, 3754225286989305626, 5, 21, 4357057001084827138, 3889245314746426802, 4592098192224425138, 3518510080511187578, 5, 5, 5, 4112356079059343954, 4050479078275291210, 3987042075743885946, 3915854509263296834, 5, 0, 3629141184707826754, 3390599602720741106, 3718939759252440242, 5, 3907769886532818914] ++ tail) = some tail from by
      intro tail
      rfl) suffix10228
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix10228 = some suffix10230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10230
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix10230 = some suffix10230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10230
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix10230 = some suffix10230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10230
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix10230 = some suffix10232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10232
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix10232 = some suffix10232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10232
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix10232 = some suffix10232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10232
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix10232 = some suffix10232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10232
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix10232 = some suffix10232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10232
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix10232 = some suffix10236 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 7645858627107902, 0, 628271853336264470] ++ tail) = some tail from by
      intro tail
      rfl) suffix10236
  | decide +kernel

noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_11.v).add v.v) T1_9 T2_4 T3_9 T4_11 v

theorem ok_root_9_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_0.l suffix10237 = some suffix10248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_0.l ([0, 7866447501392850, 898735319878425354, 457769399805614970, 178704612712447022, 1254405242447239746, 971056448814930482, 628932479435414362, 7382980254358910, 547674017477631006, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10248
  | decide +kernel

theorem ok_root_9_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_0.r suffix10248 = some suffix10266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_0.r ([0, 8248253668932434, 8055245925383074, 8818999654816442, 7914740473977886, 8336051771681722, 404468494885689842, 675535835226814458, 8116895500245986, 8792855589403386, 7940459455024414, 8756818124057798, 7866027562618118, 8318022194670806, 8239079342283910, 855292509699336738, 8028505810959630, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10266
  | decide +kernel

theorem ok_root_9_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.l suffix10266 = some suffix10288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.l ([0, 1263131254487882474, 979641912345623362, 1640932469222918922, 1496878922517629786, 637684939884649426, 1069599693122489258, 1587284780053109290, 1425383767332395514, 1902132339848378890, 1051884031063505650, 1452273599794674378, 1087165628326841462, 528947955771452982, 1387847552839462710, 1, 753925876108234382, 1478873079583210354, 1190862459728182310, 1919280752691530990, 727475397325753566, 1289713245169126678] ++ tail) = some tail from by
      intro tail
      rfl) suffix10288
  | decide +kernel

theorem ok_root_9_11_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l suffix10289 = some suffix10322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10322
  | decide +kernel

theorem ok_root_9_11_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r suffix10322 = some suffix10355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r ([0, 23, 234183647688591762, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 23, 87, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10355
  | decide +kernel

theorem ok_root_9_11_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l suffix10355 = some suffix10388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l ([0, 23, 23, 1586854424329636586, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 23, 663, 87, 23, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10388
  | decide +kernel

theorem ok_root_9_11_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r suffix10388 = some suffix10421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 87, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 87, 87, 87, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10421
  | decide +kernel

theorem ok_root_9_11_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l suffix10421 = some suffix10422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l ([7699725326343350] ++ tail) = some tail from by
      intro tail
      rfl) suffix10422
  | decide +kernel

theorem ok_root_9_11_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r suffix10422 = some suffix10423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r ([8230859118038054] ++ tail) = some tail from by
      intro tail
      rfl) suffix10423
  | decide +kernel

theorem ok_root_9_11_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l suffix10423 = some suffix10456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 673573274292939778, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 709153831344696694, 23, 1, 23, 1, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10456
  | decide +kernel

theorem ok_root_9_11_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r suffix10456 = some suffix10489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10489
  | decide +kernel

theorem ok_root_9_11_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l suffix10489 = some suffix10522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10522
  | decide +kernel

theorem ok_root_9_11_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r suffix10522 = some suffix10555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10555
  | decide +kernel

theorem ok_root_9_11_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l suffix10555 = some suffix10588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10588
  | decide +kernel

theorem ok_root_9_11_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r suffix10588 = some suffix10621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10621
  | decide +kernel

theorem ok_root_9_11_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l suffix10621 = some suffix10622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l ([629046691205806906] ++ tail) = some tail from by
      intro tail
      rfl) suffix10622
  | decide +kernel

theorem ok_root_9_11_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r suffix10622 = some suffix10623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r ([8775615028845338] ++ tail) = some tail from by
      intro tail
      rfl) suffix10623
  | decide +kernel

theorem ok_root_9_11_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l suffix10623 = some suffix10656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10656
  | decide +kernel

theorem ok_root_9_11_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r suffix10656 = some suffix10689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10689
  | decide +kernel

theorem ok_root_9_11_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l suffix10689 = some suffix10721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 23, 663, 23, 23, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix10721
  | decide +kernel

theorem ok_root_9_11_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r suffix10721 = some suffix10754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r ([0, 663, 663, 87, 87, 663, 663, 663, 663, 663, 663, 23, 87, 23, 663, 23, 23, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix10754
  | decide +kernel

theorem ok_root_9_11_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l suffix10754 = some suffix10787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 23, 663, 663, 23, 23, 663, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix10787
  | decide +kernel

theorem ok_root_9_11_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r suffix10787 = some suffix10820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 663, 87, 87, 87, 23, 23, 23, 87, 23, 23, 23, 23, 87, 87, 87, 87, 663, 87, 663, 87, 663, 87, 87, 87, 663, 663, 663, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix10820
  | decide +kernel

theorem ok_root_9_11_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l suffix10820 = some suffix10821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l ([7549848960536142] ++ tail) = some tail from by
      intro tail
      rfl) suffix10821
  | decide +kernel

theorem ok_root_9_11_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r suffix10821 = some suffix10822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r ([8159950209486374] ++ tail) = some tail from by
      intro tail
      rfl) suffix10822
  | decide +kernel

theorem ok_root_9_11_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l suffix10822 = some suffix10843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l ([0, 663, 663, 663, 663, 1, 1, 23, 23, 23, 23, 23, 23, 1, 23, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix10843
  | decide +kernel

theorem ok_root_9_11_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r suffix10843 = some suffix10874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r ([0, 23, 663, 663, 457821182616977406, 1, 8010897773014638, 1, 7734112975605734, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 1, 1, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10874
  | decide +kernel

theorem ok_root_9_11_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l suffix10874 = some suffix10907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l ([0, 663, 23, 23, 23, 23, 23, 23, 23, 663, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 663, 663, 663, 23, 663, 663, 663, 663, 663, 663, 663, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10907
  | decide +kernel

theorem ok_root_9_11_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r suffix10907 = some suffix10940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r ([0, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 663, 663, 23, 23, 663, 663, 663, 663, 663, 663, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10940
  | decide +kernel

theorem ok_root_9_11_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l suffix10940 = some suffix10973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l ([0, 23, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 663, 23, 663, 23, 663, 663, 663, 663, 663, 23, 663, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix10973
  | decide +kernel

theorem ok_root_9_11_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r suffix10973 = some suffix11006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 87, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11006
  | decide +kernel

theorem ok_root_9_11_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l suffix11006 = some suffix11027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 23, 23, 663, 663, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11027
  | decide +kernel

theorem ok_root_9_11_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r suffix11027 = some suffix11050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11050
  | decide +kernel

theorem ok_root_9_11_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l suffix11050 = some suffix11081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11081
  | decide +kernel

theorem ok_root_9_11_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r suffix11081 = some suffix11114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11114
  | decide +kernel

theorem ok_root_9_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.r suffix10288 = some suffix11114 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.r suffix10289 = some suffix11114
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10689)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10489)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10322)
            · exact ok_root_9_11_0_b3_b0
            · exact ok_root_9_11_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
            · exact ok_root_9_11_0_b3_b2
            · exact ok_root_9_11_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_9_11_0_b3_b4
            · exact ok_root_9_11_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10456)
            · exact ok_root_9_11_0_b3_b6
            · exact ok_root_9_11_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10522)
            · exact ok_root_9_11_0_b3_b8
            · exact ok_root_9_11_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10588)
            · exact ok_root_9_11_0_b3_b10
            · exact ok_root_9_11_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10622)
            · exact ok_root_9_11_0_b3_b12
            · exact ok_root_9_11_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10656)
            · exact ok_root_9_11_0_b3_b14
            · exact ok_root_9_11_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10721)
            · exact ok_root_9_11_0_b3_b16
            · exact ok_root_9_11_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
            · exact ok_root_9_11_0_b3_b18
            · exact ok_root_9_11_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10821)
            · exact ok_root_9_11_0_b3_b20
            · exact ok_root_9_11_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10843)
            · exact ok_root_9_11_0_b3_b22
            · exact ok_root_9_11_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10907)
            · exact ok_root_9_11_0_b3_b24
            · exact ok_root_9_11_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10973)
            · exact ok_root_9_11_0_b3_b26
            · exact ok_root_9_11_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11027)
            · exact ok_root_9_11_0_b3_b28
            · exact ok_root_9_11_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
            · exact ok_root_9_11_0_b3_b30
            · exact ok_root_9_11_0_b3_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
