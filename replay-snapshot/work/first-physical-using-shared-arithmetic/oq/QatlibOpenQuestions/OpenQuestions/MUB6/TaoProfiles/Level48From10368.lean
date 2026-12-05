module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_10368_10752

def cell10368 : QuadraticCell :=
  ⟨48, ![7, 9, 14, 23, 24], ![90, 114, 174, 282, 294], 6544985/10^8, 276064356/10^8⟩
theorem cell10368_ok : cell10368.linearCheck = true ∨ cell10368.check = true :=
  Or.inr (by decide +kernel)

def cell10369 : QuadraticCell :=
  ⟨48, ![7, 9, 14, 25, 27], ![90, 114, 174, 306, 330], 6544985/10^8, 211264748/10^8⟩
theorem cell10369_ok : cell10369.linearCheck = true ∨ cell10369.check = true :=
  Or.inl (by decide +kernel)

def cell10370 : QuadraticCell :=
  ⟨48, ![7, 9, 14, 36, 38], ![90, 114, 174, 438, 462], 6544985/10^8, 209337326/10^8⟩
theorem cell10370_ok : cell10370.linearCheck = true ∨ cell10370.check = true :=
  Or.inl (by decide +kernel)

def cell10371 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 22, 24], ![90, 114, 186, 270, 294], 6544985/10^8, 285721039/10^8⟩
theorem cell10371_ok : cell10371.linearCheck = true ∨ cell10371.check = true :=
  Or.inl (by decide +kernel)

def cell10372 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 22, 25], ![90, 114, 186, 270, 306], 6544985/10^8, 272665607/10^8⟩
theorem cell10372_ok : cell10372.linearCheck = true ∨ cell10372.check = true :=
  Or.inr (by decide +kernel)

def cell10373 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 23, 24], ![90, 114, 186, 282, 294], 6544985/10^8, 273345940/10^8⟩
theorem cell10373_ok : cell10373.linearCheck = true ∨ cell10373.check = true :=
  Or.inr (by decide +kernel)

def cell10374 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 25, 27], ![90, 114, 186, 306, 330], 6544985/10^8, 208547429/10^8⟩
theorem cell10374_ok : cell10374.linearCheck = true ∨ cell10374.check = true :=
  Or.inl (by decide +kernel)

def cell10375 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 36, 38], ![90, 114, 186, 438, 462], 6544985/10^8, 196257485/10^8⟩
theorem cell10375_ok : cell10375.linearCheck = true ∨ cell10375.check = true :=
  Or.inl (by decide +kernel)

def cell10376 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 36, 39], ![90, 114, 186, 438, 474], 6544985/10^8, 209337326/10^8⟩
theorem cell10376_ok : cell10376.linearCheck = true ∨ cell10376.check = true :=
  Or.inl (by decide +kernel)

def cell10377 : QuadraticCell :=
  ⟨48, ![7, 9, 15, 37, 38], ![90, 114, 186, 450, 462], 6544985/10^8, 208955050/10^8⟩
theorem cell10377_ok : cell10377.linearCheck = true ∨ cell10377.check = true :=
  Or.inl (by decide +kernel)

def cell10378 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 24, 27], ![90, 114, 198, 294, 330], 6544985/10^8, 217894799/10^8⟩
theorem cell10378_ok : cell10378.linearCheck = true ∨ cell10378.check = true :=
  Or.inr (by decide +kernel)

def cell10379 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 25, 26], ![90, 114, 198, 306, 318], 6544985/10^8, 217936712/10^8⟩
theorem cell10379_ok : cell10379.linearCheck = true ∨ cell10379.check = true :=
  Or.inr (by decide +kernel)

def cell10380 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 25, 27], ![90, 114, 198, 306, 330], 6544985/10^8, 204941388/10^8⟩
theorem cell10380_ok : cell10380.linearCheck = true ∨ cell10380.check = true :=
  Or.inl (by decide +kernel)

def cell10381 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 36, 38], ![90, 114, 198, 438, 462], 6544985/10^8, 183318288/10^8⟩
theorem cell10381_ok : cell10381.linearCheck = true ∨ cell10381.check = true :=
  Or.inl (by decide +kernel)

def cell10382 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 36, 39], ![90, 114, 198, 438, 474], 6544985/10^8, 196396110/10^8⟩
theorem cell10382_ok : cell10382.linearCheck = true ∨ cell10382.check = true :=
  Or.inl (by decide +kernel)

def cell10383 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 37, 38], ![90, 114, 198, 450, 462], 6544985/10^8, 196047571/10^8⟩
theorem cell10383_ok : cell10383.linearCheck = true ∨ cell10383.check = true :=
  Or.inl (by decide +kernel)

def cell10384 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 37, 39], ![90, 114, 198, 450, 474], 6544985/10^8, 209119662/10^8⟩
theorem cell10384_ok : cell10384.linearCheck = true ∨ cell10384.check = true :=
  Or.inl (by decide +kernel)

def cell10385 : QuadraticCell :=
  ⟨48, ![7, 9, 16, 38, 38], ![90, 114, 198, 462, 462], 6544985/10^8, 209074529/10^8⟩
theorem cell10385_ok : cell10385.linearCheck = true ∨ cell10385.check = true :=
  Or.inl (by decide +kernel)

def cell10386 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 24, 27], ![90, 114, 210, 294, 330], 6544985/10^8, 213286664/10^8⟩
theorem cell10386_ok : cell10386.linearCheck = true ∨ cell10386.check = true :=
  Or.inr (by decide +kernel)

def cell10387 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 25, 26], ![90, 114, 210, 306, 318], 6544985/10^8, 213522837/10^8⟩
theorem cell10387_ok : cell10387.linearCheck = true ∨ cell10387.check = true :=
  Or.inr (by decide +kernel)

def cell10388 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 25, 27], ![90, 114, 210, 306, 330], 6544985/10^8, 200462298/10^8⟩
theorem cell10388_ok : cell10388.linearCheck = true ∨ cell10388.check = true :=
  Or.inl (by decide +kernel)

def cell10389 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 36, 38], ![90, 114, 210, 438, 462], 6544985/10^8, 170797932/10^8⟩
theorem cell10389_ok : cell10389.linearCheck = true ∨ cell10389.check = true :=
  Or.inl (by decide +kernel)

def cell10390 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 36, 39], ![90, 114, 210, 438, 474], 6544985/10^8, 183867414/10^8⟩
theorem cell10390_ok : cell10390.linearCheck = true ∨ cell10390.check = true :=
  Or.inl (by decide +kernel)

def cell10391 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 37, 38], ![90, 114, 210, 450, 462], 6544985/10^8, 183588209/10^8⟩
theorem cell10391_ok : cell10391.linearCheck = true ∨ cell10391.check = true :=
  Or.inl (by decide +kernel)

def cell10392 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 37, 39], ![90, 114, 210, 450, 474], 6544985/10^8, 196648082/10^8⟩
theorem cell10392_ok : cell10392.linearCheck = true ∨ cell10392.check = true :=
  Or.inl (by decide +kernel)

def cell10393 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 38, 38], ![90, 114, 210, 462, 462], 6544985/10^8, 196636675/10^8⟩
theorem cell10393_ok : cell10393.linearCheck = true ∨ cell10393.check = true :=
  Or.inl (by decide +kernel)

def cell10394 : QuadraticCell :=
  ⟨48, ![7, 9, 17, 38, 39], ![90, 114, 210, 462, 474], 6544985/10^8, 209692865/10^8⟩
theorem cell10394_ok : cell10394.linearCheck = true ∨ cell10394.check = true :=
  Or.inl (by decide +kernel)

def cell10395 : QuadraticCell :=
  ⟨48, ![7, 9, 18, 38, 38], ![90, 114, 222, 462, 462], 6544985/10^8, 184981294/10^8⟩
theorem cell10395_ok : cell10395.linearCheck = true ∨ cell10395.check = true :=
  Or.inl (by decide +kernel)

def cell10396 : QuadraticCell :=
  ⟨48, ![7, 9, 18, 38, 39], ![90, 114, 222, 462, 474], 6544985/10^8, 198007671/10^8⟩
theorem cell10396_ok : cell10396.linearCheck = true ∨ cell10396.check = true :=
  Or.inl (by decide +kernel)

def cell10397 : QuadraticCell :=
  ⟨48, ![7, 9, 18, 38, 40], ![90, 114, 222, 462, 486], 6544985/10^8, 210795162/10^8⟩
theorem cell10397_ok : cell10397.linearCheck = true ∨ cell10397.check = true :=
  Or.inl (by decide +kernel)

def cell10398 : QuadraticCell :=
  ⟨48, ![7, 9, 18, 39, 39], ![90, 114, 222, 474, 474], 6544985/10^8, 211040759/10^8⟩
theorem cell10398_ok : cell10398.linearCheck = true ∨ cell10398.check = true :=
  Or.inl (by decide +kernel)

def cell10399 : QuadraticCell :=
  ⟨48, ![7, 9, 19, 38, 38], ![90, 114, 234, 462, 462], 6544985/10^8, 174483678/10^8⟩
theorem cell10399_ok : cell10399.linearCheck = true ∨ cell10399.check = true :=
  Or.inl (by decide +kernel)

def cell10400 : QuadraticCell :=
  ⟨48, ![7, 9, 19, 38, 39], ![90, 114, 234, 462, 474], 6544985/10^8, 187449071/10^8⟩
theorem cell10400_ok : cell10400.linearCheck = true ∨ cell10400.check = true :=
  Or.inl (by decide +kernel)

def cell10401 : QuadraticCell :=
  ⟨48, ![7, 9, 19, 38, 40], ![90, 114, 234, 462, 486], 6544985/10^8, 200121363/10^8⟩
theorem cell10401_ok : cell10401.linearCheck = true ∨ cell10401.check = true :=
  Or.inl (by decide +kernel)

def cell10402 : QuadraticCell :=
  ⟨48, ![7, 9, 19, 39, 39], ![90, 114, 234, 474, 474], 6544985/10^8, 200429438/10^8⟩
theorem cell10402_ok : cell10402.linearCheck = true ∨ cell10402.check = true :=
  Or.inl (by decide +kernel)

def cell10403 : QuadraticCell :=
  ⟨48, ![7, 9, 20, 38, 40], ![90, 114, 246, 462, 486], 6544985/10^8, 190908696/10^8⟩
theorem cell10403_ok : cell10403.linearCheck = true ∨ cell10403.check = true :=
  Or.inl (by decide +kernel)

def cell10404 : QuadraticCell :=
  ⟨48, ![7, 9, 21, 38, 40], ![90, 114, 258, 462, 486], 6544985/10^8, 183545498/10^8⟩
theorem cell10404_ok : cell10404.linearCheck = true ∨ cell10404.check = true :=
  Or.inl (by decide +kernel)

def cell10405 : QuadraticCell :=
  ⟨48, ![7, 9, 22, 38, 40], ![90, 114, 270, 462, 486], 6544985/10^8, 178393371/10^8⟩
theorem cell10405_ok : cell10405.linearCheck = true ∨ cell10405.check = true :=
  Or.inl (by decide +kernel)

def cell10406 : QuadraticCell :=
  ⟨48, ![7, 9, 23, 38, 40], ![90, 114, 282, 462, 486], 6544985/10^8, 175737794/10^8⟩
theorem cell10406_ok : cell10406.linearCheck = true ∨ cell10406.check = true :=
  Or.inl (by decide +kernel)

def cell10407 : QuadraticCell :=
  ⟨48, ![7, 9, 26, 38, 38], ![90, 114, 318, 462, 462], 6544985/10^8, 163250730/10^8⟩
theorem cell10407_ok : cell10407.linearCheck = true ∨ cell10407.check = true :=
  Or.inl (by decide +kernel)

def cell10408 : QuadraticCell :=
  ⟨48, ![7, 9, 26, 38, 39], ![90, 114, 318, 462, 474], 6544985/10^8, 173742103/10^8⟩
theorem cell10408_ok : cell10408.linearCheck = true ∨ cell10408.check = true :=
  Or.inl (by decide +kernel)

def cell10409 : QuadraticCell :=
  ⟨48, ![7, 9, 26, 39, 39], ![90, 114, 318, 474, 474], 6544985/10^8, 184564464/10^8⟩
theorem cell10409_ok : cell10409.linearCheck = true ∨ cell10409.check = true :=
  Or.inl (by decide +kernel)

def cell10410 : QuadraticCell :=
  ⟨48, ![7, 9, 27, 38, 38], ![90, 114, 330, 462, 462], 6544985/10^8, 171617738/10^8⟩
theorem cell10410_ok : cell10410.linearCheck = true ∨ cell10410.check = true :=
  Or.inl (by decide +kernel)

def cell10411 : QuadraticCell :=
  ⟨48, ![7, 9, 27, 38, 39], ![90, 114, 330, 462, 474], 6544985/10^8, 181626445/10^8⟩
theorem cell10411_ok : cell10411.linearCheck = true ∨ cell10411.check = true :=
  Or.inl (by decide +kernel)

def cell10412 : QuadraticCell :=
  ⟨48, ![7, 9, 27, 39, 39], ![90, 114, 330, 474, 474], 6544985/10^8, 192004918/10^8⟩
theorem cell10412_ok : cell10412.linearCheck = true ∨ cell10412.check = true :=
  Or.inl (by decide +kernel)

def cell10413 : QuadraticCell :=
  ⟨48, ![7, 9, 28, 38, 38], ![90, 114, 342, 462, 462], 6544985/10^8, 181687674/10^8⟩
theorem cell10413_ok : cell10413.linearCheck = true ∨ cell10413.check = true :=
  Or.inl (by decide +kernel)

def cell10414 : QuadraticCell :=
  ⟨48, ![7, 9, 28, 38, 39], ![90, 114, 342, 462, 474], 6544985/10^8, 191286684/10^8⟩
theorem cell10414_ok : cell10414.linearCheck = true ∨ cell10414.check = true :=
  Or.inl (by decide +kernel)

def cell10415 : QuadraticCell :=
  ⟨48, ![7, 9, 28, 39, 39], ![90, 114, 342, 474, 474], 6544985/10^8, 201278377/10^8⟩
theorem cell10415_ok : cell10415.linearCheck = true ∨ cell10415.check = true :=
  Or.inl (by decide +kernel)

def cell10416 : QuadraticCell :=
  ⟨48, ![7, 9, 29, 38, 38], ![90, 114, 354, 462, 462], 6544985/10^8, 193036824/10^8⟩
theorem cell10416_ok : cell10416.linearCheck = true ∨ cell10416.check = true :=
  Or.inl (by decide +kernel)

def cell10417 : QuadraticCell :=
  ⟨48, ![7, 9, 29, 38, 39], ![90, 114, 354, 462, 474], 6544985/10^8, 202316507/10^8⟩
theorem cell10417_ok : cell10417.linearCheck = true ∨ cell10417.check = true :=
  Or.inl (by decide +kernel)

def cell10418 : QuadraticCell :=
  ⟨48, ![7, 9, 29, 39, 39], ![90, 114, 354, 474, 474], 6544985/10^8, 211997472/10^8⟩
theorem cell10418_ok : cell10418.linearCheck = true ∨ cell10418.check = true :=
  Or.inl (by decide +kernel)

def cell10419 : QuadraticCell :=
  ⟨48, ![7, 10, 14, 25, 27], ![90, 126, 174, 306, 330], 6544985/10^8, 216867620/10^8⟩
theorem cell10419_ok : cell10419.linearCheck = true ∨ cell10419.check = true :=
  Or.inr (by decide +kernel)

def cell10420 : QuadraticCell :=
  ⟨48, ![7, 10, 14, 26, 26], ![90, 126, 174, 318, 318], 6544985/10^8, 216671203/10^8⟩
theorem cell10420_ok : cell10420.linearCheck = true ∨ cell10420.check = true :=
  Or.inr (by decide +kernel)

def cell10421 : QuadraticCell :=
  ⟨48, ![7, 10, 14, 26, 27], ![90, 126, 174, 318, 330], 6544985/10^8, 203806922/10^8⟩
theorem cell10421_ok : cell10421.linearCheck = true ∨ cell10421.check = true :=
  Or.inl (by decide +kernel)

def cell10422 : QuadraticCell :=
  ⟨48, ![7, 10, 14, 27, 27], ![90, 126, 174, 330, 330], 6544985/10^8, 190972036/10^8⟩
theorem cell10422_ok : cell10422.linearCheck = true ∨ cell10422.check = true :=
  Or.inl (by decide +kernel)

def cell10423 : QuadraticCell :=
  ⟨48, ![7, 10, 15, 25, 27], ![90, 126, 186, 306, 330], 6544985/10^8, 214854116/10^8⟩
theorem cell10423_ok : cell10423.linearCheck = true ∨ cell10423.check = true :=
  Or.inr (by decide +kernel)

def cell10424 : QuadraticCell :=
  ⟨48, ![7, 10, 15, 26, 26], ![90, 126, 186, 318, 318], 6544985/10^8, 214759874/10^8⟩
theorem cell10424_ok : cell10424.linearCheck = true ∨ cell10424.check = true :=
  Or.inr (by decide +kernel)

def cell10425 : QuadraticCell :=
  ⟨48, ![7, 10, 15, 26, 27], ![90, 126, 186, 318, 330], 6544985/10^8, 201773771/10^8⟩
theorem cell10425_ok : cell10425.linearCheck = true ∨ cell10425.check = true :=
  Or.inl (by decide +kernel)

def cell10426 : QuadraticCell :=
  ⟨48, ![7, 10, 15, 27, 27], ![90, 126, 186, 330, 330], 6544985/10^8, 188800720/10^8⟩
theorem cell10426_ok : cell10426.linearCheck = true ∨ cell10426.check = true :=
  Or.inl (by decide +kernel)

def cell10427 : QuadraticCell :=
  ⟨48, ![7, 10, 16, 26, 26], ![90, 126, 198, 318, 318], 6544985/10^8, 211935424/10^8⟩
theorem cell10427_ok : cell10427.linearCheck = true ∨ cell10427.check = true :=
  Or.inl (by decide +kernel)

def cell10428 : QuadraticCell :=
  ⟨48, ![7, 10, 16, 26, 27], ![90, 126, 198, 318, 330], 6544985/10^8, 198877204/10^8⟩
theorem cell10428_ok : cell10428.linearCheck = true ∨ cell10428.check = true :=
  Or.inl (by decide +kernel)

def cell10429 : QuadraticCell :=
  ⟨48, ![7, 10, 16, 27, 27], ![90, 126, 198, 330, 330], 6544985/10^8, 185822136/10^8⟩
theorem cell10429_ok : cell10429.linearCheck = true ∨ cell10429.check = true :=
  Or.inl (by decide +kernel)

def cell10430 : QuadraticCell :=
  ⟨48, ![7, 10, 17, 26, 26], ![90, 126, 210, 318, 318], 6544985/10^8, 208210215/10^8⟩
theorem cell10430_ok : cell10430.linearCheck = true ∨ cell10430.check = true :=
  Or.inl (by decide +kernel)

def cell10431 : QuadraticCell :=
  ⟨48, ![7, 10, 17, 26, 27], ![90, 126, 210, 318, 330], 6544985/10^8, 195129652/10^8⟩
theorem cell10431_ok : cell10431.linearCheck = true ∨ cell10431.check = true :=
  Or.inl (by decide +kernel)

def cell10432 : QuadraticCell :=
  ⟨48, ![7, 10, 17, 27, 27], ![90, 126, 210, 330, 330], 6544985/10^8, 182049098/10^8⟩
theorem cell10432_ok : cell10432.linearCheck = true ∨ cell10432.check = true :=
  Or.inl (by decide +kernel)

def cell10433 : QuadraticCell :=
  ⟨48, ![7, 11, 14, 24, 24], ![90, 138, 174, 294, 294], 6544985/10^8, 273552381/10^8⟩
theorem cell10433_ok : cell10433.linearCheck = true ∨ cell10433.check = true :=
  Or.inr (by decide +kernel)

def cell10434 : QuadraticCell :=
  ⟨48, ![7, 11, 14, 25, 27], ![90, 138, 174, 306, 330], 6544985/10^8, 221563392/10^8⟩
theorem cell10434_ok : cell10434.linearCheck = true ∨ cell10434.check = true :=
  Or.inr (by decide +kernel)

def cell10435 : QuadraticCell :=
  ⟨48, ![7, 11, 14, 26, 26], ![90, 138, 174, 318, 318], 6544985/10^8, 221461800/10^8⟩
theorem cell10435_ok : cell10435.linearCheck = true ∨ cell10435.check = true :=
  Or.inr (by decide +kernel)

def cell10436 : QuadraticCell :=
  ⟨48, ![7, 11, 14, 26, 27], ![90, 138, 174, 318, 330], 6544985/10^8, 208482799/10^8⟩
theorem cell10436_ok : cell10436.linearCheck = true ∨ cell10436.check = true :=
  Or.inl (by decide +kernel)

def cell10437 : QuadraticCell :=
  ⟨48, ![7, 11, 14, 27, 27], ![90, 138, 174, 330, 330], 6544985/10^8, 195517344/10^8⟩
theorem cell10437_ok : cell10437.linearCheck = true ∨ cell10437.check = true :=
  Or.inl (by decide +kernel)

def cell10438 : QuadraticCell :=
  ⟨48, ![7, 11, 15, 24, 24], ![90, 138, 186, 294, 294], 6544985/10^8, 272095911/10^8⟩
theorem cell10438_ok : cell10438.linearCheck = true ∨ cell10438.check = true :=
  Or.inr (by decide +kernel)

def cell10439 : QuadraticCell :=
  ⟨48, ![7, 11, 15, 25, 27], ![90, 138, 186, 306, 330], 6544985/10^8, 220266707/10^8⟩
theorem cell10439_ok : cell10439.linearCheck = true ∨ cell10439.check = true :=
  Or.inr (by decide +kernel)

def cell10440 : QuadraticCell :=
  ⟨48, ![7, 11, 15, 26, 26], ![90, 138, 186, 318, 318], 6544985/10^8, 220265932/10^8⟩
theorem cell10440_ok : cell10440.linearCheck = true ∨ cell10440.check = true :=
  Or.inr (by decide +kernel)

def cell10441 : QuadraticCell :=
  ⟨48, ![7, 11, 15, 26, 27], ![90, 138, 186, 318, 330], 6544985/10^8, 207212040/10^8⟩
theorem cell10441_ok : cell10441.linearCheck = true ∨ cell10441.check = true :=
  Or.inl (by decide +kernel)

def cell10442 : QuadraticCell :=
  ⟨48, ![7, 11, 15, 27, 27], ![90, 138, 186, 330, 330], 6544985/10^8, 194161746/10^8⟩
theorem cell10442_ok : cell10442.linearCheck = true ∨ cell10442.check = true :=
  Or.inl (by decide +kernel)

def cell10443 : QuadraticCell :=
  ⟨48, ![7, 11, 16, 26, 26], ![90, 138, 198, 318, 318], 6544985/10^8, 218136176/10^8⟩
theorem cell10443_ok : cell10443.linearCheck = true ∨ cell10443.check = true :=
  Or.inr (by decide +kernel)

def cell10444 : QuadraticCell :=
  ⟨48, ![7, 11, 16, 26, 27], ![90, 138, 198, 318, 330], 6544985/10^8, 205055619/10^8⟩
theorem cell10444_ok : cell10444.linearCheck = true ∨ cell10444.check = true :=
  Or.inl (by decide +kernel)

def cell10445 : QuadraticCell :=
  ⟨48, ![7, 11, 16, 27, 27], ![90, 138, 198, 330, 330], 6544985/10^8, 191975071/10^8⟩
theorem cell10445_ok : cell10445.linearCheck = true ∨ cell10445.check = true :=
  Or.inl (by decide +kernel)

def cell10446 : QuadraticCell :=
  ⟨48, ![7, 11, 17, 26, 26], ![90, 138, 210, 318, 318], 6544985/10^8, 215081930/10^8⟩
theorem cell10446_ok : cell10446.linearCheck = true ∨ cell10446.check = true :=
  Or.inr (by decide +kernel)

def cell10447 : QuadraticCell :=
  ⟨48, ![7, 11, 17, 26, 27], ![90, 138, 210, 318, 330], 6544985/10^8, 202022824/10^8⟩
theorem cell10447_ok : cell10447.linearCheck = true ∨ cell10447.check = true :=
  Or.inl (by decide +kernel)

def cell10448 : QuadraticCell :=
  ⟨48, ![7, 11, 17, 27, 27], ![90, 138, 210, 330, 330], 6544985/10^8, 188966695/10^8⟩
theorem cell10448_ok : cell10448.linearCheck = true ∨ cell10448.check = true :=
  Or.inl (by decide +kernel)

def cell10449 : QuadraticCell :=
  ⟨48, ![7, 12, 16, 26, 27], ![90, 150, 198, 318, 330], 6544985/10^8, 210369439/10^8⟩
theorem cell10449_ok : cell10449.linearCheck = true ∨ cell10449.check = true :=
  Or.inl (by decide +kernel)

def cell10450 : QuadraticCell :=
  ⟨48, ![7, 12, 16, 27, 27], ![90, 150, 198, 330, 330], 6544985/10^8, 197309314/10^8⟩
theorem cell10450_ok : cell10450.linearCheck = true ∨ cell10450.check = true :=
  Or.inl (by decide +kernel)

def cell10451 : QuadraticCell :=
  ⟨48, ![7, 12, 17, 26, 27], ![90, 150, 210, 318, 330], 6544985/10^8, 208067790/10^8⟩
theorem cell10451_ok : cell10451.linearCheck = true ∨ cell10451.check = true :=
  Or.inl (by decide +kernel)

def cell10452 : QuadraticCell :=
  ⟨48, ![7, 12, 17, 27, 27], ![90, 150, 210, 330, 330], 6544985/10^8, 195080597/10^8⟩
theorem cell10452_ok : cell10452.linearCheck = true ∨ cell10452.check = true :=
  Or.inl (by decide +kernel)

def cell10453 : QuadraticCell :=
  ⟨48, ![7, 13, 16, 26, 27], ![90, 162, 198, 318, 330], 6544985/10^8, 214794910/10^8⟩
theorem cell10453_ok : cell10453.linearCheck = true ∨ cell10453.check = true :=
  Or.inr (by decide +kernel)

def cell10454 : QuadraticCell :=
  ⟨48, ![7, 13, 16, 27, 27], ![90, 162, 198, 330, 330], 6544985/10^8, 201801755/10^8⟩
theorem cell10454_ok : cell10454.linearCheck = true ∨ cell10454.check = true :=
  Or.inl (by decide +kernel)

def cell10455 : QuadraticCell :=
  ⟨48, ![7, 13, 17, 26, 27], ![90, 162, 210, 318, 330], 6544985/10^8, 213237230/10^8⟩
theorem cell10455_ok : cell10455.linearCheck = true ∨ cell10455.check = true :=
  Or.inr (by decide +kernel)

def cell10456 : QuadraticCell :=
  ⟨48, ![7, 13, 17, 27, 27], ![90, 162, 210, 330, 330], 6544985/10^8, 200364121/10^8⟩
theorem cell10456_ok : cell10456.linearCheck = true ∨ cell10456.check = true :=
  Or.inl (by decide +kernel)

def cell10457 : QuadraticCell :=
  ⟨48, ![8, 8, 8, 26, 26], ![102, 102, 102, 318, 318], 6544985/10^8, 209301940/10^8⟩
theorem cell10457_ok : cell10457.linearCheck = true ∨ cell10457.check = true :=
  Or.inl (by decide +kernel)

def cell10458 : QuadraticCell :=
  ⟨48, ![8, 8, 8, 26, 27], ![102, 102, 102, 318, 330], 6544985/10^8, 198651841/10^8⟩
theorem cell10458_ok : cell10458.linearCheck = true ∨ cell10458.check = true :=
  Or.inl (by decide +kernel)

def cell10459 : QuadraticCell :=
  ⟨48, ![8, 8, 8, 27, 27], ![102, 102, 102, 330, 330], 6544985/10^8, 188308287/10^8⟩
theorem cell10459_ok : cell10459.linearCheck = true ∨ cell10459.check = true :=
  Or.inl (by decide +kernel)

def cell10460 : QuadraticCell :=
  ⟨48, ![8, 8, 9, 26, 26], ![102, 102, 114, 318, 318], 6544985/10^8, 212089430/10^8⟩
theorem cell10460_ok : cell10460.linearCheck = true ∨ cell10460.check = true :=
  Or.inl (by decide +kernel)

def cell10461 : QuadraticCell :=
  ⟨48, ![8, 8, 9, 26, 27], ![102, 102, 114, 318, 330], 6544985/10^8, 200985577/10^8⟩
theorem cell10461_ok : cell10461.linearCheck = true ∨ cell10461.check = true :=
  Or.inl (by decide +kernel)

def cell10462 : QuadraticCell :=
  ⟨48, ![8, 8, 9, 27, 27], ![102, 102, 114, 330, 330], 6544985/10^8, 190133331/10^8⟩
theorem cell10462_ok : cell10462.linearCheck = true ∨ cell10462.check = true :=
  Or.inl (by decide +kernel)

def cell10463 : QuadraticCell :=
  ⟨48, ![8, 8, 10, 26, 26], ![102, 102, 126, 318, 318], 6544985/10^8, 213973454/10^8⟩
theorem cell10463_ok : cell10463.linearCheck = true ∨ cell10463.check = true :=
  Or.inr (by decide +kernel)

def cell10464 : QuadraticCell :=
  ⟨48, ![8, 8, 10, 26, 27], ![102, 102, 126, 318, 330], 6544985/10^8, 202458868/10^8⟩
theorem cell10464_ok : cell10464.linearCheck = true ∨ cell10464.check = true :=
  Or.inl (by decide +kernel)

def cell10465 : QuadraticCell :=
  ⟨48, ![8, 8, 10, 27, 27], ![102, 102, 126, 330, 330], 6544985/10^8, 191145895/10^8⟩
theorem cell10465_ok : cell10465.linearCheck = true ∨ cell10465.check = true :=
  Or.inl (by decide +kernel)

def cell10466 : QuadraticCell :=
  ⟨48, ![8, 8, 11, 26, 26], ![102, 102, 138, 318, 318], 6544985/10^8, 214945821/10^8⟩
theorem cell10466_ok : cell10466.linearCheck = true ∨ cell10466.check = true :=
  Or.inr (by decide +kernel)

def cell10467 : QuadraticCell :=
  ⟨48, ![8, 8, 11, 26, 27], ![102, 102, 138, 318, 330], 6544985/10^8, 203065402/10^8⟩
theorem cell10467_ok : cell10467.linearCheck = true ∨ cell10467.check = true :=
  Or.inl (by decide +kernel)

def cell10468 : QuadraticCell :=
  ⟨48, ![8, 8, 11, 27, 27], ![102, 102, 138, 330, 330], 6544985/10^8, 191341617/10^8⟩
theorem cell10468_ok : cell10468.linearCheck = true ∨ cell10468.check = true :=
  Or.inl (by decide +kernel)

def cell10469 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 22, 24], ![102, 102, 150, 270, 294], 6544985/10^8, 292564100/10^8⟩
theorem cell10469_ok : cell10469.linearCheck = true ∨ cell10469.check = true :=
  Or.inl (by decide +kernel)

def cell10470 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 22, 25], ![102, 102, 150, 270, 306], 6544985/10^8, 279523378/10^8⟩
theorem cell10470_ok : cell10470.linearCheck = true ∨ cell10470.check = true :=
  Or.inl (by decide +kernel)

def cell10471 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 23, 24], ![102, 102, 150, 282, 294], 6544985/10^8, 279718122/10^8⟩
theorem cell10471_ok : cell10471.linearCheck = true ∨ cell10471.check = true :=
  Or.inl (by decide +kernel)

def cell10472 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 25, 27], ![102, 102, 150, 306, 330], 6544985/10^8, 215501912/10^8⟩
theorem cell10472_ok : cell10472.linearCheck = true ∨ cell10472.check = true :=
  Or.inr (by decide +kernel)

def cell10473 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 26, 26], ![102, 102, 150, 318, 318], 6544985/10^8, 215002305/10^8⟩
theorem cell10473_ok : cell10473.linearCheck = true ∨ cell10473.check = true :=
  Or.inr (by decide +kernel)

def cell10474 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 26, 27], ![102, 102, 150, 318, 330], 6544985/10^8, 202802580/10^8⟩
theorem cell10474_ok : cell10474.linearCheck = true ∨ cell10474.check = true :=
  Or.inl (by decide +kernel)

def cell10475 : QuadraticCell :=
  ⟨48, ![8, 8, 12, 27, 27], ![102, 102, 150, 330, 330], 6544985/10^8, 190719655/10^8⟩
theorem cell10475_ok : cell10475.linearCheck = true ∨ cell10475.check = true :=
  Or.inl (by decide +kernel)

def cell10476 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 22, 24], ![102, 102, 162, 270, 294], 6544985/10^8, 291857736/10^8⟩
theorem cell10476_ok : cell10476.linearCheck = true ∨ cell10476.check = true :=
  Or.inl (by decide +kernel)

def cell10477 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 22, 25], ![102, 102, 162, 270, 306], 6544985/10^8, 278783974/10^8⟩
theorem cell10477_ok : cell10477.linearCheck = true ∨ cell10477.check = true :=
  Or.inl (by decide +kernel)

def cell10478 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 23, 24], ![102, 102, 162, 282, 294], 6544985/10^8, 279137927/10^8⟩
theorem cell10478_ok : cell10478.linearCheck = true ∨ cell10478.check = true :=
  Or.inl (by decide +kernel)

def cell10479 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 25, 27], ![102, 102, 162, 306, 330], 6544985/10^8, 214541976/10^8⟩
theorem cell10479_ok : cell10479.linearCheck = true ∨ cell10479.check = true :=
  Or.inr (by decide +kernel)

def cell10480 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 26, 26], ![102, 102, 162, 318, 318], 6544985/10^8, 214142661/10^8⟩
theorem cell10480_ok : cell10480.linearCheck = true ∨ cell10480.check = true :=
  Or.inr (by decide +kernel)

def cell10481 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 26, 27], ![102, 102, 162, 318, 330], 6544985/10^8, 201671527/10^8⟩
theorem cell10481_ok : cell10481.linearCheck = true ∨ cell10481.check = true :=
  Or.inl (by decide +kernel)

def cell10482 : QuadraticCell :=
  ⟨48, ![8, 8, 13, 27, 27], ![102, 102, 162, 330, 330], 6544985/10^8, 189282688/10^8⟩
theorem cell10482_ok : cell10482.linearCheck = true ∨ cell10482.check = true :=
  Or.inl (by decide +kernel)

def cell10483 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 22, 24], ![102, 102, 174, 270, 294], 6544985/10^8, 290028069/10^8⟩
theorem cell10483_ok : cell10483.linearCheck = true ∨ cell10483.check = true :=
  Or.inl (by decide +kernel)

def cell10484 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 22, 25], ![102, 102, 174, 270, 306], 6544985/10^8, 276948577/10^8⟩
theorem cell10484_ok : cell10484.linearCheck = true ∨ cell10484.check = true :=
  Or.inr (by decide +kernel)

def cell10485 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 23, 24], ![102, 102, 174, 282, 294], 6544985/10^8, 277460416/10^8⟩
theorem cell10485_ok : cell10485.linearCheck = true ∨ cell10485.check = true :=
  Or.inr (by decide +kernel)

def cell10486 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 24, 28], ![102, 102, 174, 294, 342], 6544985/10^8, 213635088/10^8⟩
theorem cell10486_ok : cell10486.linearCheck = true ∨ cell10486.check = true :=
  Or.inr (by decide +kernel)

def cell10487 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 24, 29], ![102, 102, 174, 294, 354], 6544985/10^8, 202454075/10^8⟩
theorem cell10487_ok : cell10487.linearCheck = true ∨ cell10487.check = true :=
  Or.inl (by decide +kernel)

def cell10488 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 25, 27], ![102, 102, 174, 306, 330], 6544985/10^8, 212668275/10^8⟩
theorem cell10488_ok : cell10488.linearCheck = true ∨ cell10488.check = true :=
  Or.inr (by decide +kernel)

def cell10489 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 25, 28], ![102, 102, 174, 306, 342], 6544985/10^8, 200554711/10^8⟩
theorem cell10489_ok : cell10489.linearCheck = true ∨ cell10489.check = true :=
  Or.inl (by decide +kernel)

def cell10490 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 25, 29], ![102, 102, 174, 306, 354], 6544985/10^8, 189383876/10^8⟩
theorem cell10490_ok : cell10490.linearCheck = true ∨ cell10490.check = true :=
  Or.inl (by decide +kernel)

def cell10491 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 26, 26], ![102, 102, 174, 318, 318], 6544985/10^8, 212370623/10^8⟩
theorem cell10491_ok : cell10491.linearCheck = true ∨ cell10491.check = true :=
  Or.inr (by decide +kernel)

def cell10492 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 26, 27], ![102, 102, 174, 318, 330], 6544985/10^8, 199677091/10^8⟩
theorem cell10492_ok : cell10492.linearCheck = true ∨ cell10492.check = true :=
  Or.inl (by decide +kernel)

def cell10493 : QuadraticCell :=
  ⟨48, ![8, 8, 14, 27, 27], ![102, 102, 174, 330, 330], 6544985/10^8, 187036908/10^8⟩
theorem cell10493_ok : cell10493.linearCheck = true ∨ cell10493.check = true :=
  Or.inl (by decide +kernel)

def cell10494 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 22, 24], ![102, 102, 186, 270, 294], 6544985/10^8, 287085351/10^8⟩
theorem cell10494_ok : cell10494.linearCheck = true ∨ cell10494.check = true :=
  Or.inl (by decide +kernel)

def cell10495 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 22, 25], ![102, 102, 186, 270, 306], 6544985/10^8, 274027008/10^8⟩
theorem cell10495_ok : cell10495.linearCheck = true ∨ cell10495.check = true :=
  Or.inr (by decide +kernel)

def cell10496 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 23, 24], ![102, 102, 186, 282, 294], 6544985/10^8, 274694562/10^8⟩
theorem cell10496_ok : cell10496.linearCheck = true ∨ cell10496.check = true :=
  Or.inr (by decide +kernel)

def cell10497 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 24, 28], ![102, 102, 186, 294, 342], 6544985/10^8, 210552362/10^8⟩
theorem cell10497_ok : cell10497.linearCheck = true ∨ cell10497.check = true :=
  Or.inl (by decide +kernel)

def cell10498 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 24, 29], ![102, 102, 186, 294, 354], 6544985/10^8, 198975952/10^8⟩
theorem cell10498_ok : cell10498.linearCheck = true ∨ cell10498.check = true :=
  Or.inl (by decide +kernel)

def cell10499 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 25, 27], ![102, 102, 186, 306, 330], 6544985/10^8, 209888964/10^8⟩
theorem cell10499_ok : cell10499.linearCheck = true ∨ cell10499.check = true :=
  Or.inl (by decide +kernel)

def cell10500 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 25, 28], ![102, 102, 186, 306, 342], 6544985/10^8, 197492045/10^8⟩
theorem cell10500_ok : cell10500.linearCheck = true ∨ cell10500.check = true :=
  Or.inl (by decide +kernel)

def cell10501 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 25, 29], ![102, 102, 186, 306, 354], 6544985/10^8, 185899432/10^8⟩
theorem cell10501_ok : cell10501.linearCheck = true ∨ cell10501.check = true :=
  Or.inl (by decide +kernel)

def cell10502 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 26, 26], ![102, 102, 186, 318, 318], 6544985/10^8, 209693897/10^8⟩
theorem cell10502_ok : cell10502.linearCheck = true ∨ cell10502.check = true :=
  Or.inl (by decide +kernel)

def cell10503 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 26, 27], ![102, 102, 186, 318, 330], 6544985/10^8, 196827817/10^8⟩
theorem cell10503_ok : cell10503.linearCheck = true ∨ cell10503.check = true :=
  Or.inl (by decide +kernel)

def cell10504 : QuadraticCell :=
  ⟨48, ![8, 8, 15, 27, 27], ![102, 102, 186, 330, 330], 6544985/10^8, 183991995/10^8⟩
theorem cell10504_ok : cell10504.linearCheck = true ∨ cell10504.check = true :=
  Or.inl (by decide +kernel)

def cell10505 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 24, 27], ![102, 102, 198, 294, 330], 6544985/10^8, 219179129/10^8⟩
theorem cell10505_ok : cell10505.linearCheck = true ∨ cell10505.check = true :=
  Or.inr (by decide +kernel)

def cell10506 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 24, 28], ![102, 102, 198, 294, 342], 6544985/10^8, 206574597/10^8⟩
theorem cell10506_ok : cell10506.linearCheck = true ∨ cell10506.check = true :=
  Or.inl (by decide +kernel)

def cell10507 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 24, 29], ![102, 102, 198, 294, 354], 6544985/10^8, 194647193/10^8⟩
theorem cell10507_ok : cell10507.linearCheck = true ∨ cell10507.check = true :=
  Or.inl (by decide +kernel)

def cell10508 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 25, 27], ![102, 102, 198, 306, 330], 6544985/10^8, 206216151/10^8⟩
theorem cell10508_ok : cell10508.linearCheck = true ∨ cell10508.check = true :=
  Or.inl (by decide +kernel)

def cell10509 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 25, 28], ![102, 102, 198, 306, 342], 6544985/10^8, 193584171/10^8⟩
theorem cell10509_ok : cell10509.linearCheck = true ∨ cell10509.check = true :=
  Or.inl (by decide +kernel)

def cell10510 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 25, 29], ![102, 102, 198, 306, 354], 6544985/10^8, 181619535/10^8⟩
theorem cell10510_ok : cell10510.linearCheck = true ∨ cell10510.check = true :=
  Or.inl (by decide +kernel)

def cell10511 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 26, 26], ![102, 102, 198, 318, 318], 6544985/10^8, 206124129/10^8⟩
theorem cell10511_ok : cell10511.linearCheck = true ∨ cell10511.check = true :=
  Or.inl (by decide +kernel)

def cell10512 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 26, 27], ![102, 102, 198, 318, 330], 6544985/10^8, 193135917/10^8⟩
theorem cell10512_ok : cell10512.linearCheck = true ∨ cell10512.check = true :=
  Or.inl (by decide +kernel)

def cell10513 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 27, 27], ![102, 102, 198, 330, 330], 6544985/10^8, 180161077/10^8⟩
theorem cell10513_ok : cell10513.linearCheck = true ∨ cell10513.check = true :=
  Or.inl (by decide +kernel)

def cell10514 : QuadraticCell :=
  ⟨48, ![8, 8, 16, 38, 38], ![102, 102, 198, 462, 462], 6544985/10^8, 210314399/10^8⟩
theorem cell10514_ok : cell10514.linearCheck = true ∨ cell10514.check = true :=
  Or.inl (by decide +kernel)

def cell10515 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 24, 27], ![102, 102, 210, 294, 330], 6544985/10^8, 214505016/10^8⟩
theorem cell10515_ok : cell10515.linearCheck = true ∨ cell10515.check = true :=
  Or.inr (by decide +kernel)

def cell10516 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 24, 28], ![102, 102, 210, 294, 342], 6544985/10^8, 201719217/10^8⟩
theorem cell10516_ok : cell10516.linearCheck = true ∨ cell10516.check = true :=
  Or.inl (by decide +kernel)

def cell10517 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 24, 29], ![102, 102, 210, 294, 354], 6544985/10^8, 189486432/10^8⟩
theorem cell10517_ok : cell10517.linearCheck = true ∨ cell10517.check = true :=
  Or.inl (by decide +kernel)

def cell10518 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 25, 26], ![102, 102, 210, 306, 318], 6544985/10^8, 214721909/10^8⟩
theorem cell10518_ok : cell10518.linearCheck = true ∨ cell10518.check = true :=
  Or.inr (by decide +kernel)

def cell10519 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 25, 27], ![102, 102, 210, 306, 330], 6544985/10^8, 201665850/10^8⟩
theorem cell10519_ok : cell10519.linearCheck = true ∨ cell10519.check = true :=
  Or.inl (by decide +kernel)

def cell10520 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 25, 28], ![102, 102, 210, 306, 342], 6544985/10^8, 188847855/10^8⟩
theorem cell10520_ok : cell10520.linearCheck = true ∨ cell10520.check = true :=
  Or.inl (by decide +kernel)

def cell10521 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 25, 29], ![102, 102, 210, 306, 354], 6544985/10^8, 176562557/10^8⟩
theorem cell10521_ok : cell10521.linearCheck = true ∨ cell10521.check = true :=
  Or.inl (by decide +kernel)

def cell10522 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 26, 26], ![102, 102, 210, 318, 318], 6544985/10^8, 201676866/10^8⟩
theorem cell10522_ok : cell10522.linearCheck = true ∨ cell10522.check = true :=
  Or.inl (by decide +kernel)

def cell10523 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 26, 27], ![102, 102, 210, 318, 330], 6544985/10^8, 188617213/10^8⟩
theorem cell10523_ok : cell10523.linearCheck = true ∨ cell10523.check = true :=
  Or.inl (by decide +kernel)

def cell10524 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 27, 27], ![102, 102, 210, 330, 330], 6544985/10^8, 175560684/10^8⟩
theorem cell10524_ok : cell10524.linearCheck = true ∨ cell10524.check = true :=
  Or.inl (by decide +kernel)

def cell10525 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 38, 38], ![102, 102, 210, 462, 462], 6544985/10^8, 197853036/10^8⟩
theorem cell10525_ok : cell10525.linearCheck = true ∨ cell10525.check = true :=
  Or.inl (by decide +kernel)

def cell10526 : QuadraticCell :=
  ⟨48, ![8, 8, 17, 38, 39], ![102, 102, 210, 462, 474], 6544985/10^8, 210913711/10^8⟩
theorem cell10526_ok : cell10526.linearCheck = true ∨ cell10526.check = true :=
  Or.inl (by decide +kernel)

def cell10527 : QuadraticCell :=
  ⟨48, ![8, 8, 18, 26, 26], ![102, 102, 222, 318, 318], 6544985/10^8, 196371499/10^8⟩
theorem cell10527_ok : cell10527.linearCheck = true ∨ cell10527.check = true :=
  Or.inl (by decide +kernel)

def cell10528 : QuadraticCell :=
  ⟨48, ![8, 8, 18, 26, 27], ![102, 102, 222, 318, 330], 6544985/10^8, 183291072/10^8⟩
theorem cell10528_ok : cell10528.linearCheck = true ∨ cell10528.check = true :=
  Or.inl (by decide +kernel)

def cell10529 : QuadraticCell :=
  ⟨48, ![8, 8, 18, 27, 27], ![102, 102, 222, 330, 330], 6544985/10^8, 170210675/10^8⟩
theorem cell10529_ok : cell10529.linearCheck = true ∨ cell10529.check = true :=
  Or.inl (by decide +kernel)

def cell10530 : QuadraticCell :=
  ⟨48, ![8, 8, 18, 38, 38], ![102, 102, 222, 462, 462], 6544985/10^8, 186159968/10^8⟩
theorem cell10530_ok : cell10530.linearCheck = true ∨ cell10530.check = true :=
  Or.inl (by decide +kernel)

def cell10531 : QuadraticCell :=
  ⟨48, ![8, 8, 18, 38, 39], ![102, 102, 222, 462, 474], 6544985/10^8, 199193742/10^8⟩
theorem cell10531_ok : cell10531.linearCheck = true ∨ cell10531.check = true :=
  Or.inl (by decide +kernel)

def cell10532 : QuadraticCell :=
  ⟨48, ![8, 8, 18, 39, 39], ![102, 102, 222, 474, 474], 6544985/10^8, 212233281/10^8⟩
theorem cell10532_ok : cell10532.linearCheck = true ∨ cell10532.check = true :=
  Or.inr (by decide +kernel)

def cell10533 : QuadraticCell :=
  ⟨48, ![8, 8, 19, 26, 26], ![102, 102, 234, 318, 318], 6544985/10^8, 190231207/10^8⟩
theorem cell10533_ok : cell10533.linearCheck = true ∨ cell10533.check = true :=
  Or.inl (by decide +kernel)

def cell10534 : QuadraticCell :=
  ⟨48, ![8, 8, 19, 26, 27], ![102, 102, 234, 318, 330], 6544985/10^8, 177180322/10^8⟩
theorem cell10534_ok : cell10534.linearCheck = true ∨ cell10534.check = true :=
  Or.inl (by decide +kernel)

def cell10535 : QuadraticCell :=
  ⟨48, ![8, 8, 19, 27, 27], ![102, 102, 234, 330, 330], 6544985/10^8, 164134171/10^8⟩
theorem cell10535_ok : cell10535.linearCheck = true ∨ cell10535.check = true :=
  Or.inl (by decide +kernel)

def cell10536 : QuadraticCell :=
  ⟨48, ![8, 8, 19, 38, 38], ![102, 102, 234, 462, 462], 6544985/10^8, 175607819/10^8⟩
theorem cell10536_ok : cell10536.linearCheck = true ∨ cell10536.check = true :=
  Or.inl (by decide +kernel)

def cell10537 : QuadraticCell :=
  ⟨48, ![8, 8, 19, 38, 39], ![102, 102, 234, 462, 474], 6544985/10^8, 188585154/10^8⟩
theorem cell10537_ok : cell10537.linearCheck = true ∨ cell10537.check = true :=
  Or.inl (by decide +kernel)

def cell10538 : QuadraticCell :=
  ⟨48, ![8, 8, 19, 39, 39], ![102, 102, 234, 474, 474], 6544985/10^8, 201575843/10^8⟩
theorem cell10538_ok : cell10538.linearCheck = true ∨ cell10538.check = true :=
  Or.inl (by decide +kernel)

def cell10539 : QuadraticCell :=
  ⟨48, ![8, 8, 28, 38, 38], ![102, 102, 342, 462, 462], 6544985/10^8, 181832169/10^8⟩
theorem cell10539_ok : cell10539.linearCheck = true ∨ cell10539.check = true :=
  Or.inl (by decide +kernel)

def cell10540 : QuadraticCell :=
  ⟨48, ![8, 8, 28, 38, 39], ![102, 102, 342, 462, 474], 6544985/10^8, 191511818/10^8⟩
theorem cell10540_ok : cell10540.linearCheck = true ∨ cell10540.check = true :=
  Or.inl (by decide +kernel)

def cell10541 : QuadraticCell :=
  ⟨48, ![8, 8, 29, 38, 38], ![102, 102, 354, 462, 462], 6544985/10^8, 193121579/10^8⟩
theorem cell10541_ok : cell10541.linearCheck = true ∨ cell10541.check = true :=
  Or.inl (by decide +kernel)

def cell10542 : QuadraticCell :=
  ⟨48, ![8, 8, 29, 38, 39], ![102, 102, 354, 462, 474], 6544985/10^8, 202480498/10^8⟩
theorem cell10542_ok : cell10542.linearCheck = true ∨ cell10542.check = true :=
  Or.inl (by decide +kernel)

def cell10543 : QuadraticCell :=
  ⟨48, ![8, 8, 30, 38, 38], ![102, 102, 366, 462, 462], 6544985/10^8, 205320810/10^8⟩
theorem cell10543_ok : cell10543.linearCheck = true ∨ cell10543.check = true :=
  Or.inl (by decide +kernel)

def cell10544 : QuadraticCell :=
  ⟨48, ![8, 8, 30, 38, 39], ![102, 102, 366, 462, 474], 6544985/10^8, 214452790/10^8⟩
theorem cell10544_ok : cell10544.linearCheck = true ∨ cell10544.check = true :=
  Or.inr (by decide +kernel)

def cell10545 : QuadraticCell :=
  ⟨48, ![8, 9, 9, 26, 26], ![102, 114, 114, 318, 318], 6544985/10^8, 215635702/10^8⟩
theorem cell10545_ok : cell10545.linearCheck = true ∨ cell10545.check = true :=
  Or.inr (by decide +kernel)

def cell10546 : QuadraticCell :=
  ⟨48, ![8, 9, 9, 26, 27], ![102, 114, 114, 318, 330], 6544985/10^8, 204132447/10^8⟩
theorem cell10546_ok : cell10546.linearCheck = true ∨ cell10546.check = true :=
  Or.inl (by decide +kernel)

def cell10547 : QuadraticCell :=
  ⟨48, ![8, 9, 9, 27, 27], ![102, 114, 114, 330, 330], 6544985/10^8, 192830395/10^8⟩
theorem cell10547_ok : cell10547.linearCheck = true ∨ cell10547.check = true :=
  Or.inl (by decide +kernel)

def cell10548 : QuadraticCell :=
  ⟨48, ![8, 9, 10, 24, 24], ![102, 114, 126, 294, 294], 6544985/10^8, 269403461/10^8⟩
theorem cell10548_ok : cell10548.linearCheck = true ∨ cell10548.check = true :=
  Or.inr (by decide +kernel)

def cell10549 : QuadraticCell :=
  ⟨48, ![8, 9, 10, 26, 26], ![102, 114, 126, 318, 318], 6544985/10^8, 218267603/10^8⟩
theorem cell10549_ok : cell10549.linearCheck = true ∨ cell10549.check = true :=
  Or.inr (by decide +kernel)

def cell10550 : QuadraticCell :=
  ⟨48, ![8, 9, 10, 26, 27], ![102, 114, 126, 318, 330], 6544985/10^8, 206406698/10^8⟩
theorem cell10550_ok : cell10550.linearCheck = true ∨ cell10550.check = true :=
  Or.inl (by decide +kernel)

def cell10551 : QuadraticCell :=
  ⟨48, ![8, 9, 10, 27, 27], ![102, 114, 126, 330, 330], 6544985/10^8, 194702103/10^8⟩
theorem cell10551_ok : cell10551.linearCheck = true ∨ cell10551.check = true :=
  Or.inl (by decide +kernel)

def cell10552 : QuadraticCell :=
  ⟨48, ![8, 9, 11, 24, 24], ![102, 114, 138, 294, 294], 6544985/10^8, 271596922/10^8⟩
theorem cell10552_ok : cell10552.linearCheck = true ∨ cell10552.check = true :=
  Or.inr (by decide +kernel)

def cell10553 : QuadraticCell :=
  ⟨48, ![8, 9, 11, 26, 26], ![102, 114, 138, 318, 318], 6544985/10^8, 219973541/10^8⟩
theorem cell10553_ok : cell10553.linearCheck = true ∨ cell10553.check = true :=
  Or.inr (by decide +kernel)

def cell10554 : QuadraticCell :=
  ⟨48, ![8, 9, 11, 26, 27], ![102, 114, 138, 318, 330], 6544985/10^8, 207798543/10^8⟩
theorem cell10554_ok : cell10554.linearCheck = true ∨ cell10554.check = true :=
  Or.inl (by decide +kernel)

def cell10555 : QuadraticCell :=
  ⟨48, ![8, 9, 11, 27, 27], ![102, 114, 138, 330, 330], 6544985/10^8, 195740429/10^8⟩
theorem cell10555_ok : cell10555.linearCheck = true ∨ cell10555.check = true :=
  Or.inl (by decide +kernel)

def cell10556 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 22, 24], ![102, 114, 150, 270, 294], 6544985/10^8, 298454245/10^8⟩
theorem cell10556_ok : cell10556.linearCheck = true ∨ cell10556.check = true :=
  Or.inl (by decide +kernel)

def cell10557 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 22, 25], ![102, 114, 150, 270, 306], 6544985/10^8, 285382900/10^8⟩
theorem cell10557_ok : cell10557.linearCheck = true ∨ cell10557.check = true :=
  Or.inl (by decide +kernel)

def cell10558 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 23, 24], ![102, 114, 150, 282, 294], 6544985/10^8, 285718117/10^8⟩
theorem cell10558_ok : cell10558.linearCheck = true ∨ cell10558.check = true :=
  Or.inl (by decide +kernel)

def cell10559 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 23, 25], ![102, 114, 150, 282, 306], 6544985/10^8, 272642350/10^8⟩
theorem cell10559_ok : cell10559.linearCheck = true ∨ cell10559.check = true :=
  Or.inr (by decide +kernel)

def cell10560 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 24, 24], ![102, 114, 150, 294, 294], 6544985/10^8, 272711940/10^8⟩
theorem cell10560_ok : cell10560.linearCheck = true ∨ cell10560.check = true :=
  Or.inr (by decide +kernel)

def cell10561 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 25, 27], ![102, 114, 150, 306, 330], 6544985/10^8, 221156572/10^8⟩
theorem cell10561_ok : cell10561.linearCheck = true ∨ cell10561.check = true :=
  Or.inr (by decide +kernel)

def cell10562 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 26, 26], ![102, 114, 150, 318, 318], 6544985/10^8, 220746009/10^8⟩
theorem cell10562_ok : cell10562.linearCheck = true ∨ cell10562.check = true :=
  Or.inr (by decide +kernel)

def cell10563 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 26, 27], ![102, 114, 150, 318, 330], 6544985/10^8, 208301992/10^8⟩
theorem cell10563_ok : cell10563.linearCheck = true ∨ cell10563.check = true :=
  Or.inl (by decide +kernel)

def cell10564 : QuadraticCell :=
  ⟨48, ![8, 9, 12, 27, 27], ![102, 114, 150, 330, 330], 6544985/10^8, 195940921/10^8⟩
theorem cell10564_ok : cell10564.linearCheck = true ∨ cell10564.check = true :=
  Or.inl (by decide +kernel)

def cell10565 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 22, 24], ![102, 114, 162, 270, 294], 6544985/10^8, 298259083/10^8⟩
theorem cell10565_ok : cell10565.linearCheck = true ∨ cell10565.check = true :=
  Or.inl (by decide +kernel)

def cell10566 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 22, 25], ![102, 114, 162, 270, 306], 6544985/10^8, 285178792/10^8⟩
theorem cell10566_ok : cell10566.linearCheck = true ∨ cell10566.check = true :=
  Or.inl (by decide +kernel)

def cell10567 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 23, 24], ![102, 114, 162, 282, 294], 6544985/10^8, 285669312/10^8⟩
theorem cell10567_ok : cell10567.linearCheck = true ∨ cell10567.check = true :=
  Or.inl (by decide +kernel)

def cell10568 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 23, 25], ![102, 114, 162, 282, 306], 6544985/10^8, 272591204/10^8⟩
theorem cell10568_ok : cell10568.linearCheck = true ∨ cell10568.check = true :=
  Or.inr (by decide +kernel)

def cell10569 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 24, 24], ![102, 114, 162, 294, 294], 6544985/10^8, 272742703/10^8⟩
theorem cell10569_ok : cell10569.linearCheck = true ∨ cell10569.check = true :=
  Or.inr (by decide +kernel)

def cell10570 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 25, 27], ![102, 114, 162, 306, 330], 6544985/10^8, 220893126/10^8⟩
theorem cell10570_ok : cell10570.linearCheck = true ∨ cell10570.check = true :=
  Or.inr (by decide +kernel)

def cell10571 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 26, 26], ![102, 114, 162, 318, 318], 6544985/10^8, 220581611/10^8⟩
theorem cell10571_ok : cell10571.linearCheck = true ∨ cell10571.check = true :=
  Or.inr (by decide +kernel)

def cell10572 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 26, 27], ![102, 114, 162, 318, 330], 6544985/10^8, 207914880/10^8⟩
theorem cell10572_ok : cell10572.linearCheck = true ∨ cell10572.check = true :=
  Or.inl (by decide +kernel)

def cell10573 : QuadraticCell :=
  ⟨48, ![8, 9, 13, 27, 27], ![102, 114, 162, 330, 330], 6544985/10^8, 195302720/10^8⟩
theorem cell10573_ok : cell10573.linearCheck = true ∨ cell10573.check = true :=
  Or.inl (by decide +kernel)

def cell10574 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 22, 24], ![102, 114, 174, 270, 294], 6544985/10^8, 296926445/10^8⟩
theorem cell10574_ok : cell10574.linearCheck = true ∨ cell10574.check = true :=
  Or.inl (by decide +kernel)

def cell10575 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 22, 25], ![102, 114, 174, 270, 306], 6544985/10^8, 283863424/10^8⟩
theorem cell10575_ok : cell10575.linearCheck = true ∨ cell10575.check = true :=
  Or.inl (by decide +kernel)

def cell10576 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 22, 26], ![102, 114, 174, 270, 318], 6544985/10^8, 270824305/10^8⟩
theorem cell10576_ok : cell10576.linearCheck = true ∨ cell10576.check = true :=
  Or.inr (by decide +kernel)

def cell10577 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 23, 24], ![102, 114, 174, 282, 294], 6544985/10^8, 284507900/10^8⟩
theorem cell10577_ok : cell10577.linearCheck = true ∨ cell10577.check = true :=
  Or.inl (by decide +kernel)

def cell10578 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 23, 25], ![102, 114, 174, 282, 306], 6544985/10^8, 271456112/10^8⟩
theorem cell10578_ok : cell10578.linearCheck = true ∨ cell10578.check = true :=
  Or.inr (by decide +kernel)

def cell10579 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 24, 24], ![102, 114, 174, 294, 294], 6544985/10^8, 271689052/10^8⟩
theorem cell10579_ok : cell10579.linearCheck = true ∨ cell10579.check = true :=
  Or.inr (by decide +kernel)

def cell10580 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 24, 28], ![102, 114, 174, 294, 342], 6544985/10^8, 220400925/10^8⟩
theorem cell10580_ok : cell10580.linearCheck = true ∨ cell10580.check = true :=
  Or.inr (by decide +kernel)

def cell10581 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 24, 29], ![102, 114, 174, 294, 354], 6544985/10^8, 208872953/10^8⟩
theorem cell10581_ok : cell10581.linearCheck = true ∨ cell10581.check = true :=
  Or.inl (by decide +kernel)

def cell10582 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 25, 27], ![102, 114, 174, 306, 330], 6544985/10^8, 219692510/10^8⟩
theorem cell10582_ok : cell10582.linearCheck = true ∨ cell10582.check = true :=
  Or.inr (by decide +kernel)

def cell10583 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 25, 28], ![102, 114, 174, 306, 342], 6544985/10^8, 207334768/10^8⟩
theorem cell10583_ok : cell10583.linearCheck = true ∨ cell10583.check = true :=
  Or.inl (by decide +kernel)

def cell10584 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 25, 29], ![102, 114, 174, 306, 354], 6544985/10^8, 195794300/10^8⟩
theorem cell10584_ok : cell10584.linearCheck = true ∨ cell10584.check = true :=
  Or.inl (by decide +kernel)

def cell10585 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 26, 26], ![102, 114, 174, 318, 318], 6544985/10^8, 219481069/10^8⟩
theorem cell10585_ok : cell10585.linearCheck = true ∨ cell10585.check = true :=
  Or.inr (by decide +kernel)

def cell10586 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 26, 27], ![102, 114, 174, 318, 330], 6544985/10^8, 206638870/10^8⟩
theorem cell10586_ok : cell10586.linearCheck = true ∨ cell10586.check = true :=
  Or.inl (by decide +kernel)

def cell10587 : QuadraticCell :=
  ⟨48, ![8, 9, 14, 27, 27], ![102, 114, 174, 330, 330], 6544985/10^8, 193828562/10^8⟩
theorem cell10587_ok : cell10587.linearCheck = true ∨ cell10587.check = true :=
  Or.inl (by decide +kernel)

def cell10588 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 22, 24], ![102, 114, 186, 270, 294], 6544985/10^8, 294463931/10^8⟩
theorem cell10588_ok : cell10588.linearCheck = true ∨ cell10588.check = true :=
  Or.inl (by decide +kernel)

def cell10589 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 22, 25], ![102, 114, 186, 270, 306], 6544985/10^8, 281443967/10^8⟩
theorem cell10589_ok : cell10589.linearCheck = true ∨ cell10589.check = true :=
  Or.inl (by decide +kernel)

def cell10590 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 23, 24], ![102, 114, 186, 282, 294], 6544985/10^8, 282240219/10^8⟩
theorem cell10590_ok : cell10590.linearCheck = true ∨ cell10590.check = true :=
  Or.inl (by decide +kernel)

def cell10591 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 24, 28], ![102, 114, 186, 294, 342], 6544985/10^8, 217969928/10^8⟩
theorem cell10591_ok : cell10591.linearCheck = true ∨ cell10591.check = true :=
  Or.inr (by decide +kernel)

def cell10592 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 24, 29], ![102, 114, 186, 294, 354], 6544985/10^8, 206091395/10^8⟩
theorem cell10592_ok : cell10592.linearCheck = true ∨ cell10592.check = true :=
  Or.inl (by decide +kernel)

def cell10593 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 25, 27], ![102, 114, 186, 306, 330], 6544985/10^8, 217560007/10^8⟩
theorem cell10593_ok : cell10593.linearCheck = true ∨ cell10593.check = true :=
  Or.inr (by decide +kernel)

def cell10594 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 25, 28], ![102, 114, 186, 306, 342], 6544985/10^8, 204964869/10^8⟩
theorem cell10594_ok : cell10594.linearCheck = true ∨ cell10594.check = true :=
  Or.inl (by decide +kernel)

def cell10595 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 25, 29], ![102, 114, 186, 306, 354], 6544985/10^8, 193053696/10^8⟩
theorem cell10595_ok : cell10595.linearCheck = true ∨ cell10595.check = true :=
  Or.inl (by decide +kernel)

def cell10596 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 26, 26], ![102, 114, 186, 318, 318], 6544985/10^8, 217449223/10^8⟩
theorem cell10596_ok : cell10596.linearCheck = true ∨ cell10596.check = true :=
  Or.inr (by decide +kernel)

def cell10597 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 26, 27], ![102, 114, 186, 318, 330], 6544985/10^8, 204479455/10^8⟩
theorem cell10597_ok : cell10597.linearCheck = true ∨ cell10597.check = true :=
  Or.inl (by decide +kernel)

def cell10598 : QuadraticCell :=
  ⟨48, ![8, 9, 15, 27, 27], ![102, 114, 186, 330, 330], 6544985/10^8, 191524767/10^8⟩
theorem cell10598_ok : cell10598.linearCheck = true ∨ cell10598.check = true :=
  Or.inl (by decide +kernel)

def cell10599 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 24, 28], ![102, 114, 198, 294, 342], 6544985/10^8, 214615885/10^8⟩
theorem cell10599_ok : cell10599.linearCheck = true ∨ cell10599.check = true :=
  Or.inr (by decide +kernel)

def cell10600 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 24, 29], ![102, 114, 198, 294, 354], 6544985/10^8, 202430445/10^8⟩
theorem cell10600_ok : cell10600.linearCheck = true ∨ cell10600.check = true :=
  Or.inl (by decide +kernel)

def cell10601 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 25, 27], ![102, 114, 198, 306, 330], 6544985/10^8, 214505016/10^8⟩
theorem cell10601_ok : cell10601.linearCheck = true ∨ cell10601.check = true :=
  Or.inr (by decide +kernel)

def cell10602 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 25, 28], ![102, 114, 198, 306, 342], 6544985/10^8, 201719217/10^8⟩
theorem cell10602_ok : cell10602.linearCheck = true ∨ cell10602.check = true :=
  Or.inl (by decide +kernel)

def cell10603 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 25, 29], ![102, 114, 198, 306, 354], 6544985/10^8, 189486432/10^8⟩
theorem cell10603_ok : cell10603.linearCheck = true ∨ cell10603.check = true :=
  Or.inl (by decide +kernel)

def cell10604 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 26, 26], ![102, 114, 198, 318, 318], 6544985/10^8, 214495016/10^8⟩
theorem cell10604_ok : cell10604.linearCheck = true ∨ cell10604.check = true :=
  Or.inr (by decide +kernel)

def cell10605 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 26, 27], ![102, 114, 198, 318, 330], 6544985/10^8, 201445928/10^8⟩
theorem cell10605_ok : cell10605.linearCheck = true ∨ cell10605.check = true :=
  Or.inl (by decide +kernel)

def cell10606 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 27, 27], ![102, 114, 198, 330, 330], 6544985/10^8, 188401214/10^8⟩
theorem cell10606_ok : cell10606.linearCheck = true ∨ cell10606.check = true :=
  Or.inl (by decide +kernel)

def cell10607 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 38, 38], ![102, 114, 198, 462, 462], 6544985/10^8, 200921442/10^8⟩
theorem cell10607_ok : cell10607.linearCheck = true ∨ cell10607.check = true :=
  Or.inl (by decide +kernel)

def cell10608 : QuadraticCell :=
  ⟨48, ![8, 9, 16, 38, 39], ![102, 114, 198, 462, 474], 6544985/10^8, 214001787/10^8⟩
theorem cell10608_ok : cell10608.linearCheck = true ∨ cell10608.check = true :=
  Or.inr (by decide +kernel)

def cell10609 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 24, 28], ![102, 114, 210, 294, 342], 6544985/10^8, 210353653/10^8⟩
theorem cell10609_ok : cell10609.linearCheck = true ∨ cell10609.check = true :=
  Or.inl (by decide +kernel)

def cell10610 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 24, 29], ![102, 114, 210, 294, 354], 6544985/10^8, 197905953/10^8⟩
theorem cell10610_ok : cell10610.linearCheck = true ∨ cell10610.check = true :=
  Or.inl (by decide +kernel)

def cell10611 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 25, 27], ![102, 114, 210, 306, 330], 6544985/10^8, 210541015/10^8⟩
theorem cell10611_ok : cell10611.linearCheck = true ∨ cell10611.check = true :=
  Or.inl (by decide +kernel)

def cell10612 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 25, 28], ![102, 114, 210, 306, 342], 6544985/10^8, 197611807/10^8⟩
theorem cell10612_ok : cell10612.linearCheck = true ∨ cell10612.check = true :=
  Or.inl (by decide +kernel)

def cell10613 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 25, 29], ![102, 114, 210, 306, 354], 6544985/10^8, 185107784/10^8⟩
theorem cell10613_ok : cell10613.linearCheck = true ∨ cell10613.check = true :=
  Or.inl (by decide +kernel)

def cell10614 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 26, 26], ![102, 114, 210, 318, 318], 6544985/10^8, 210631470/10^8⟩
theorem cell10614_ok : cell10614.linearCheck = true ∨ cell10614.check = true :=
  Or.inl (by decide +kernel)

def cell10615 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 26, 27], ![102, 114, 210, 318, 330], 6544985/10^8, 197551349/10^8⟩
theorem cell10615_ok : cell10615.linearCheck = true ∨ cell10615.check = true :=
  Or.inl (by decide +kernel)

def cell10616 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 27, 27], ![102, 114, 210, 330, 330], 6544985/10^8, 184471299/10^8⟩
theorem cell10616_ok : cell10616.linearCheck = true ∨ cell10616.check = true :=
  Or.inl (by decide +kernel)

def cell10617 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 38, 38], ![102, 114, 210, 462, 462], 6544985/10^8, 188292872/10^8⟩
theorem cell10617_ok : cell10617.linearCheck = true ∨ cell10617.check = true :=
  Or.inl (by decide +kernel)

def cell10618 : QuadraticCell :=
  ⟨48, ![8, 9, 17, 38, 39], ![102, 114, 210, 462, 474], 6544985/10^8, 201372788/10^8⟩
theorem cell10618_ok : cell10618.linearCheck = true ∨ cell10618.check = true :=
  Or.inl (by decide +kernel)

def cell10619 : QuadraticCell :=
  ⟨48, ![8, 9, 18, 26, 26], ![102, 114, 222, 318, 318], 6544985/10^8, 205875642/10^8⟩
theorem cell10619_ok : cell10619.linearCheck = true ∨ cell10619.check = true :=
  Or.inl (by decide +kernel)

def cell10620 : QuadraticCell :=
  ⟨48, ![8, 9, 18, 26, 27], ![102, 114, 222, 318, 330], 6544985/10^8, 192812488/10^8⟩
theorem cell10620_ok : cell10620.linearCheck = true ∨ cell10620.check = true :=
  Or.inl (by decide +kernel)

def cell10621 : QuadraticCell :=
  ⟨48, ![8, 9, 18, 27, 27], ![102, 114, 222, 330, 330], 6544985/10^8, 179751876/10^8⟩
theorem cell10621_ok : cell10621.linearCheck = true ∨ cell10621.check = true :=
  Or.inl (by decide +kernel)

def cell10622 : QuadraticCell :=
  ⟨48, ![8, 9, 18, 38, 38], ![102, 114, 222, 462, 462], 6544985/10^8, 176337381/10^8⟩
theorem cell10622_ok : cell10622.linearCheck = true ∨ cell10622.check = true :=
  Or.inl (by decide +kernel)

def cell10623 : QuadraticCell :=
  ⟨48, ![8, 9, 18, 38, 39], ![102, 114, 222, 462, 474], 6544985/10^8, 189408313/10^8⟩
theorem cell10623_ok : cell10623.linearCheck = true ∨ cell10623.check = true :=
  Or.inl (by decide +kernel)

def cell10624 : QuadraticCell :=
  ⟨48, ![8, 9, 19, 26, 26], ![102, 114, 234, 318, 318], 6544985/10^8, 200248586/10^8⟩
theorem cell10624_ok : cell10624.linearCheck = true ∨ cell10624.check = true :=
  Or.inl (by decide +kernel)

def cell10625 : QuadraticCell :=
  ⟨48, ![8, 9, 19, 26, 27], ![102, 114, 234, 318, 330], 6544985/10^8, 187249765/10^8⟩
theorem cell10625_ok : cell10625.linearCheck = true ∨ cell10625.check = true :=
  Or.inl (by decide +kernel)

def cell10626 : QuadraticCell :=
  ⟨48, ![8, 9, 19, 27, 27], ![102, 114, 234, 330, 330], 6544985/10^8, 174263187/10^8⟩
theorem cell10626_ok : cell10626.linearCheck = true ∨ cell10626.check = true :=
  Or.inl (by decide +kernel)

def cell10627 : QuadraticCell :=
  ⟨48, ![8, 9, 19, 38, 38], ![102, 114, 234, 462, 462], 6544985/10^8, 165426762/10^8⟩
theorem cell10627_ok : cell10627.linearCheck = true ∨ cell10627.check = true :=
  Or.inl (by decide +kernel)

def cell10628 : QuadraticCell :=
  ⟨48, ![8, 9, 19, 38, 39], ![102, 114, 234, 462, 474], 6544985/10^8, 178466502/10^8⟩
theorem cell10628_ok : cell10628.linearCheck = true ∨ cell10628.check = true :=
  Or.inl (by decide +kernel)

def cell10629 : QuadraticCell :=
  ⟨48, ![8, 9, 28, 38, 38], ![102, 114, 342, 462, 462], 6544985/10^8, 168755532/10^8⟩
theorem cell10629_ok : cell10629.linearCheck = true ∨ cell10629.check = true :=
  Or.inl (by decide +kernel)

def cell10630 : QuadraticCell :=
  ⟨48, ![8, 9, 29, 38, 38], ![102, 114, 354, 462, 462], 6544985/10^8, 180041876/10^8⟩
theorem cell10630_ok : cell10630.linearCheck = true ∨ cell10630.check = true :=
  Or.inl (by decide +kernel)

def cell10631 : QuadraticCell :=
  ⟨48, ![8, 9, 30, 38, 38], ![102, 114, 366, 462, 462], 6544985/10^8, 192248826/10^8⟩
theorem cell10631_ok : cell10631.linearCheck = true ∨ cell10631.check = true :=
  Or.inl (by decide +kernel)

def cell10632 : QuadraticCell :=
  ⟨48, ![8, 9, 31, 38, 38], ![102, 114, 378, 462, 462], 6544985/10^8, 205022617/10^8⟩
theorem cell10632_ok : cell10632.linearCheck = true ∨ cell10632.check = true :=
  Or.inl (by decide +kernel)

def cell10633 : QuadraticCell :=
  ⟨48, ![8, 10, 10, 22, 24], ![102, 126, 126, 270, 294], 6544985/10^8, 299170369/10^8⟩
theorem cell10633_ok : cell10633.linearCheck = true ∨ cell10633.check = true :=
  Or.inl (by decide +kernel)

def cell10634 : QuadraticCell :=
  ⟨48, ![8, 10, 10, 22, 25], ![102, 126, 126, 270, 306], 6544985/10^8, 286135724/10^8⟩
theorem cell10634_ok : cell10634.linearCheck = true ∨ cell10634.check = true :=
  Or.inl (by decide +kernel)

def cell10635 : QuadraticCell :=
  ⟨48, ![8, 10, 10, 23, 24], ![102, 126, 126, 282, 294], 6544985/10^8, 286310115/10^8⟩
theorem cell10635_ok : cell10635.linearCheck = true ∨ cell10635.check = true :=
  Or.inl (by decide +kernel)

def cell10636 : QuadraticCell :=
  ⟨48, ![8, 10, 10, 23, 25], ![102, 126, 126, 282, 306], 6544985/10^8, 273266848/10^8⟩
theorem cell10636_ok : cell10636.linearCheck = true ∨ cell10636.check = true :=
  Or.inr (by decide +kernel)

def cell10637 : QuadraticCell :=
  ⟨48, ![8, 10, 10, 24, 24], ![102, 126, 126, 294, 294], 6544985/10^8, 273251787/10^8⟩
theorem cell10637_ok : cell10637.linearCheck = true ∨ cell10637.check = true :=
  Or.inr (by decide +kernel)

def cell10638 : QuadraticCell :=
  ⟨48, ![8, 10, 11, 22, 24], ![102, 126, 138, 270, 294], 6544985/10^8, 301783892/10^8⟩
theorem cell10638_ok : cell10638.linearCheck = true ∨ cell10638.check = true :=
  Or.inl (by decide +kernel)

def cell10639 : QuadraticCell :=
  ⟨48, ![8, 10, 11, 22, 25], ![102, 126, 138, 270, 306], 6544985/10^8, 288713857/10^8⟩
theorem cell10639_ok : cell10639.linearCheck = true ∨ cell10639.check = true :=
  Or.inl (by decide +kernel)

def cell10640 : QuadraticCell :=
  ⟨48, ![8, 10, 11, 23, 24], ![102, 126, 138, 282, 294], 6544985/10^8, 289039946/10^8⟩
theorem cell10640_ok : cell10640.linearCheck = true ∨ cell10640.check = true :=
  Or.inl (by decide +kernel)

def cell10641 : QuadraticCell :=
  ⟨48, ![8, 10, 11, 23, 25], ![102, 126, 138, 282, 306], 6544985/10^8, 275965232/10^8⟩
theorem cell10641_ok : cell10641.linearCheck = true ∨ cell10641.check = true :=
  Or.inr (by decide +kernel)

def cell10642 : QuadraticCell :=
  ⟨48, ![8, 10, 11, 24, 24], ![102, 126, 138, 294, 294], 6544985/10^8, 276029855/10^8⟩
theorem cell10642_ok : cell10642.linearCheck = true ∨ cell10642.check = true :=
  Or.inr (by decide +kernel)

def cell10643 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 22, 24], ![102, 126, 150, 270, 294], 6544985/10^8, 303259477/10^8⟩
theorem cell10643_ok : cell10643.linearCheck = true ∨ cell10643.check = true :=
  Or.inl (by decide +kernel)

def cell10644 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 22, 25], ![102, 126, 150, 270, 306], 6544985/10^8, 290178940/10^8⟩
theorem cell10644_ok : cell10644.linearCheck = true ∨ cell10644.check = true :=
  Or.inl (by decide +kernel)

def cell10645 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 23, 24], ![102, 126, 150, 282, 294], 6544985/10^8, 290657100/10^8⟩
theorem cell10645_ok : cell10645.linearCheck = true ∨ cell10645.check = true :=
  Or.inl (by decide +kernel)

def cell10646 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 23, 25], ![102, 126, 150, 282, 306], 6544985/10^8, 277578100/10^8⟩
theorem cell10646_ok : cell10646.linearCheck = true ∨ cell10646.check = true :=
  Or.inr (by decide +kernel)

def cell10647 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 24, 24], ![102, 126, 150, 294, 294], 6544985/10^8, 277722775/10^8⟩
theorem cell10647_ok : cell10647.linearCheck = true ∨ cell10647.check = true :=
  Or.inl (by decide +kernel)

def cell10648 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 26, 27], ![102, 126, 150, 318, 330], 6544985/10^8, 212921154/10^8⟩
theorem cell10648_ok : cell10648.linearCheck = true ∨ cell10648.check = true :=
  Or.inr (by decide +kernel)

def cell10649 : QuadraticCell :=
  ⟨48, ![8, 10, 12, 27, 27], ![102, 126, 150, 330, 330], 6544985/10^8, 200325288/10^8⟩
theorem cell10649_ok : cell10649.linearCheck = true ∨ cell10649.check = true :=
  Or.inl (by decide +kernel)

def cell10650 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 22, 24], ![102, 126, 162, 270, 294], 6544985/10^8, 303588555/10^8⟩
theorem cell10650_ok : cell10650.linearCheck = true ∨ cell10650.check = true :=
  Or.inl (by decide +kernel)

def cell10651 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 22, 25], ![102, 126, 162, 270, 306], 6544985/10^8, 290522835/10^8⟩
theorem cell10651_ok : cell10651.linearCheck = true ∨ cell10651.check = true :=
  Or.inl (by decide +kernel)

def cell10652 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 23, 24], ![102, 126, 162, 282, 294], 6544985/10^8, 291152571/10^8⟩
theorem cell10652_ok : cell10652.linearCheck = true ∨ cell10652.check = true :=
  Or.inl (by decide +kernel)

def cell10653 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 23, 25], ![102, 126, 162, 282, 306], 6544985/10^8, 278096875/10^8⟩
theorem cell10653_ok : cell10653.linearCheck = true ∨ cell10653.check = true :=
  Or.inl (by decide +kernel)

def cell10654 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 24, 24], ![102, 126, 162, 294, 294], 6544985/10^8, 278321535/10^8⟩
theorem cell10654_ok : cell10654.linearCheck = true ∨ cell10654.check = true :=
  Or.inl (by decide +kernel)

def cell10655 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 26, 27], ![102, 126, 162, 318, 330], 6544985/10^8, 213284907/10^8⟩
theorem cell10655_ok : cell10655.linearCheck = true ∨ cell10655.check = true :=
  Or.inr (by decide +kernel)

def cell10656 : QuadraticCell :=
  ⟨48, ![8, 10, 13, 27, 27], ![102, 126, 162, 330, 330], 6544985/10^8, 200491111/10^8⟩
theorem cell10656_ok : cell10656.linearCheck = true ∨ cell10656.check = true :=
  Or.inl (by decide +kernel)

def cell10657 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 22, 24], ![102, 126, 174, 270, 294], 6544985/10^8, 302769224/10^8⟩
theorem cell10657_ok : cell10657.linearCheck = true ∨ cell10657.check = true :=
  Or.inl (by decide +kernel)

def cell10658 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 22, 25], ![102, 126, 174, 270, 306], 6544985/10^8, 289743639/10^8⟩
theorem cell10658_ok : cell10658.linearCheck = true ∨ cell10658.check = true :=
  Or.inl (by decide +kernel)

def cell10659 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 22, 26], ![102, 126, 174, 270, 318], 6544985/10^8, 276672432/10^8⟩
theorem cell10659_ok : cell10659.linearCheck = true ∨ cell10659.check = true :=
  Or.inr (by decide +kernel)

def cell10660 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 23, 24], ![102, 126, 174, 282, 294], 6544985/10^8, 290523610/10^8⟩
theorem cell10660_ok : cell10660.linearCheck = true ∨ cell10660.check = true :=
  Or.inl (by decide +kernel)

def cell10661 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 23, 25], ![102, 126, 174, 282, 306], 6544985/10^8, 277518804/10^8⟩
theorem cell10661_ok : cell10661.linearCheck = true ∨ cell10661.check = true :=
  Or.inr (by decide +kernel)

def cell10662 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 24, 24], ![102, 126, 174, 294, 294], 6544985/10^8, 277822955/10^8⟩
theorem cell10662_ok : cell10662.linearCheck = true ∨ cell10662.check = true :=
  Or.inl (by decide +kernel)

def cell10663 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 26, 27], ![102, 126, 174, 318, 330], 6544985/10^8, 212738892/10^8⟩
theorem cell10663_ok : cell10663.linearCheck = true ∨ cell10663.check = true :=
  Or.inr (by decide +kernel)

def cell10664 : QuadraticCell :=
  ⟨48, ![8, 10, 14, 27, 27], ![102, 126, 174, 330, 330], 6544985/10^8, 199798407/10^8⟩
theorem cell10664_ok : cell10664.linearCheck = true ∨ cell10664.check = true :=
  Or.inl (by decide +kernel)

def cell10665 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 22, 24], ![102, 126, 186, 270, 294], 6544985/10^8, 300806227/10^8⟩
theorem cell10665_ok : cell10665.linearCheck = true ∨ cell10665.check = true :=
  Or.inl (by decide +kernel)

def cell10666 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 22, 25], ![102, 126, 186, 270, 306], 6544985/10^8, 287845669/10^8⟩
theorem cell10666_ok : cell10666.linearCheck = true ∨ cell10666.check = true :=
  Or.inl (by decide +kernel)

def cell10667 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 22, 26], ![102, 126, 186, 270, 318], 6544985/10^8, 274765453/10^8⟩
theorem cell10667_ok : cell10667.linearCheck = true ∨ cell10667.check = true :=
  Or.inr (by decide +kernel)

def cell10668 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 23, 24], ![102, 126, 186, 282, 294], 6544985/10^8, 288773707/10^8⟩
theorem cell10668_ok : cell10668.linearCheck = true ∨ cell10668.check = true :=
  Or.inl (by decide +kernel)

def cell10669 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 23, 25], ![102, 126, 186, 282, 306], 6544985/10^8, 275846954/10^8⟩
theorem cell10669_ok : cell10669.linearCheck = true ∨ cell10669.check = true :=
  Or.inr (by decide +kernel)

def cell10670 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 24, 24], ![102, 126, 186, 294, 294], 6544985/10^8, 276229681/10^8⟩
theorem cell10670_ok : cell10670.linearCheck = true ∨ cell10670.check = true :=
  Or.inr (by decide +kernel)

def cell10671 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 26, 27], ![102, 126, 186, 318, 330], 6544985/10^8, 211285473/10^8⟩
theorem cell10671_ok : cell10671.linearCheck = true ∨ cell10671.check = true :=
  Or.inl (by decide +kernel)

def cell10672 : QuadraticCell :=
  ⟨48, ![8, 10, 15, 27, 27], ![102, 126, 186, 330, 330], 6544985/10^8, 198250140/10^8⟩
theorem cell10672_ok : cell10672.linearCheck = true ∨ cell10672.check = true :=
  Or.inl (by decide +kernel)

def cell10673 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 22, 24], ![102, 126, 198, 270, 294], 6544985/10^8, 297710990/10^8⟩
theorem cell10673_ok : cell10673.linearCheck = true ∨ cell10673.check = true :=
  Or.inl (by decide +kernel)

def cell10674 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 22, 25], ![102, 126, 198, 270, 306], 6544985/10^8, 284839487/10^8⟩
theorem cell10674_ok : cell10674.linearCheck = true ∨ cell10674.check = true :=
  Or.inl (by decide +kernel)

def cell10675 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 23, 24], ![102, 126, 198, 282, 294], 6544985/10^8, 285912615/10^8⟩
theorem cell10675_ok : cell10675.linearCheck = true ∨ cell10675.check = true :=
  Or.inl (by decide +kernel)

def cell10676 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 23, 25], ![102, 126, 198, 282, 306], 6544985/10^8, 273090219/10^8⟩
theorem cell10676_ok : cell10676.linearCheck = true ∨ cell10676.check = true :=
  Or.inr (by decide +kernel)

def cell10677 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 24, 24], ![102, 126, 198, 294, 294], 6544985/10^8, 273550194/10^8⟩
theorem cell10677_ok : cell10677.linearCheck = true ∨ cell10677.check = true :=
  Or.inr (by decide +kernel)

def cell10678 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 24, 29], ![102, 126, 198, 294, 354], 6544985/10^8, 209376115/10^8⟩
theorem cell10678_ok : cell10678.linearCheck = true ∨ cell10678.check = true :=
  Or.inl (by decide +kernel)

def cell10679 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 25, 28], ![102, 126, 198, 306, 342], 6544985/10^8, 209024995/10^8⟩
theorem cell10679_ok : cell10679.linearCheck = true ∨ cell10679.check = true :=
  Or.inl (by decide +kernel)

def cell10680 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 25, 29], ![102, 126, 198, 306, 354], 6544985/10^8, 196556415/10^8⟩
theorem cell10680_ok : cell10680.linearCheck = true ∨ cell10680.check = true :=
  Or.inl (by decide +kernel)

def cell10681 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 26, 27], ![102, 126, 198, 318, 330], 6544985/10^8, 208930948/10^8⟩
theorem cell10681_ok : cell10681.linearCheck = true ∨ cell10681.check = true :=
  Or.inl (by decide +kernel)

def cell10682 : QuadraticCell :=
  ⟨48, ![8, 10, 16, 27, 27], ![102, 126, 198, 330, 330], 6544985/10^8, 195852942/10^8⟩
theorem cell10682_ok : cell10682.linearCheck = true ∨ cell10682.check = true :=
  Or.inl (by decide +kernel)

def cell10683 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 22, 24], ![102, 126, 210, 270, 294], 6544985/10^8, 293501693/10^8⟩
theorem cell10683_ok : cell10683.linearCheck = true ∨ cell10683.check = true :=
  Or.inl (by decide +kernel)

def cell10684 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 22, 25], ![102, 126, 210, 270, 306], 6544985/10^8, 280741957/10^8⟩
theorem cell10684_ok : cell10684.linearCheck = true ∨ cell10684.check = true :=
  Or.inl (by decide +kernel)

def cell10685 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 23, 24], ![102, 126, 210, 282, 294], 6544985/10^8, 281956396/10^8⟩
theorem cell10685_ok : cell10685.linearCheck = true ∨ cell10685.check = true :=
  Or.inl (by decide +kernel)

def cell10686 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 24, 28], ![102, 126, 210, 294, 342], 6544985/10^8, 218148443/10^8⟩
theorem cell10686_ok : cell10686.linearCheck = true ∨ cell10686.check = true :=
  Or.inr (by decide +kernel)

def cell10687 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 24, 29], ![102, 126, 210, 294, 354], 6544985/10^8, 205512433/10^8⟩
theorem cell10687_ok : cell10687.linearCheck = true ∨ cell10687.check = true :=
  Or.inl (by decide +kernel)

def cell10688 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 25, 27], ![102, 126, 210, 306, 330], 6544985/10^8, 218583216/10^8⟩
theorem cell10688_ok : cell10688.linearCheck = true ∨ cell10688.check = true :=
  Or.inr (by decide +kernel)

def cell10689 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 25, 28], ![102, 126, 210, 306, 342], 6544985/10^8, 205571287/10^8⟩
theorem cell10689_ok : cell10689.linearCheck = true ∨ cell10689.check = true :=
  Or.inl (by decide +kernel)

def cell10690 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 25, 29], ![102, 126, 210, 306, 354], 6544985/10^8, 192879573/10^8⟩
theorem cell10690_ok : cell10690.linearCheck = true ∨ cell10690.check = true :=
  Or.inl (by decide +kernel)

def cell10691 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 26, 26], ![102, 126, 210, 318, 318], 6544985/10^8, 218755431/10^8⟩
theorem cell10691_ok : cell10691.linearCheck = true ∨ cell10691.check = true :=
  Or.inr (by decide +kernel)

def cell10692 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 26, 27], ![102, 126, 210, 318, 330], 6544985/10^8, 205685527/10^8⟩
theorem cell10692_ok : cell10692.linearCheck = true ∨ cell10692.check = true :=
  Or.inl (by decide +kernel)

def cell10693 : QuadraticCell :=
  ⟨48, ![8, 10, 17, 27, 27], ![102, 126, 210, 330, 330], 6544985/10^8, 192617080/10^8⟩
theorem cell10693_ok : cell10693.linearCheck = true ∨ cell10693.check = true :=
  Or.inl (by decide +kernel)

def cell10694 : QuadraticCell :=
  ⟨48, ![8, 10, 18, 26, 26], ![102, 126, 222, 318, 318], 6544985/10^8, 214579135/10^8⟩
theorem cell10694_ok : cell10694.linearCheck = true ∨ cell10694.check = true :=
  Or.inr (by decide +kernel)

def cell10695 : QuadraticCell :=
  ⟨48, ![8, 10, 18, 26, 27], ![102, 126, 222, 318, 330], 6544985/10^8, 201563288/10^8⟩
theorem cell10695_ok : cell10695.linearCheck = true ∨ cell10695.check = true :=
  Or.inl (by decide +kernel)

def cell10696 : QuadraticCell :=
  ⟨48, ![8, 10, 18, 27, 27], ![102, 126, 222, 330, 330], 6544985/10^8, 188556407/10^8⟩
theorem cell10696_ok : cell10696.linearCheck = true ∨ cell10696.check = true :=
  Or.inl (by decide +kernel)

def cell10697 : QuadraticCell :=
  ⟨48, ![8, 10, 19, 26, 26], ![102, 126, 234, 318, 318], 6544985/10^8, 209499111/10^8⟩
theorem cell10697_ok : cell10697.linearCheck = true ∨ cell10697.check = true :=
  Or.inl (by decide +kernel)

def cell10698 : QuadraticCell :=
  ⟨48, ![8, 10, 19, 26, 27], ![102, 126, 234, 318, 330], 6544985/10^8, 196582131/10^8⟩
theorem cell10698_ok : cell10698.linearCheck = true ∨ cell10698.check = true :=
  Or.inl (by decide +kernel)

def cell10699 : QuadraticCell :=
  ⟨48, ![8, 10, 19, 27, 27], ![102, 126, 234, 330, 330], 6544985/10^8, 183688314/10^8⟩
theorem cell10699_ok : cell10699.linearCheck = true ∨ cell10699.check = true :=
  Or.inl (by decide +kernel)

def cell10700 : QuadraticCell :=
  ⟨48, ![8, 11, 11, 22, 24], ![102, 138, 138, 270, 294], 6544985/10^8, 304936602/10^8⟩
theorem cell10700_ok : cell10700.linearCheck = true ∨ cell10700.check = true :=
  Or.inl (by decide +kernel)

def cell10701 : QuadraticCell :=
  ⟨48, ![8, 11, 11, 22, 25], ![102, 138, 138, 270, 306], 6544985/10^8, 291856019/10^8⟩
theorem cell10701_ok : cell10701.linearCheck = true ∨ cell10701.check = true :=
  Or.inl (by decide +kernel)

def cell10702 : QuadraticCell :=
  ⟨48, ![8, 11, 11, 23, 24], ![102, 138, 138, 282, 294], 6544985/10^8, 292330128/10^8⟩
theorem cell10702_ok : cell10702.linearCheck = true ∨ cell10702.check = true :=
  Or.inl (by decide +kernel)

def cell10703 : QuadraticCell :=
  ⟨48, ![8, 11, 11, 23, 25], ![102, 138, 138, 282, 306], 6544985/10^8, 279250879/10^8⟩
theorem cell10703_ok : cell10703.linearCheck = true ∨ cell10703.check = true :=
  Or.inl (by decide +kernel)

def cell10704 : QuadraticCell :=
  ⟨48, ![8, 11, 11, 24, 24], ![102, 138, 138, 294, 294], 6544985/10^8, 279393321/10^8⟩
theorem cell10704_ok : cell10704.linearCheck = true ∨ cell10704.check = true :=
  Or.inl (by decide +kernel)

def cell10705 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 22, 24], ![102, 138, 150, 270, 294], 6544985/10^8, 306950162/10^8⟩
theorem cell10705_ok : cell10705.linearCheck = true ∨ cell10705.check = true :=
  Or.inl (by decide +kernel)

def cell10706 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 22, 25], ![102, 138, 150, 270, 306], 6544985/10^8, 293883207/10^8⟩
theorem cell10706_ok : cell10706.linearCheck = true ∨ cell10706.check = true :=
  Or.inl (by decide +kernel)

def cell10707 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 23, 24], ![102, 138, 150, 282, 294], 6544985/10^8, 294505757/10^8⟩
theorem cell10707_ok : cell10707.linearCheck = true ∨ cell10707.check = true :=
  Or.inl (by decide +kernel)

def cell10708 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 23, 25], ![102, 138, 150, 282, 306], 6544985/10^8, 281448262/10^8⟩
theorem cell10708_ok : cell10708.linearCheck = true ∨ cell10708.check = true :=
  Or.inl (by decide +kernel)

def cell10709 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 24, 24], ![102, 138, 150, 294, 294], 6544985/10^8, 281668892/10^8⟩
theorem cell10709_ok : cell10709.linearCheck = true ∨ cell10709.check = true :=
  Or.inl (by decide +kernel)

def cell10710 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 26, 27], ![102, 138, 150, 318, 330], 6544985/10^8, 216639536/10^8⟩
theorem cell10710_ok : cell10710.linearCheck = true ∨ cell10710.check = true :=
  Or.inr (by decide +kernel)

def cell10711 : QuadraticCell :=
  ⟨48, ![8, 11, 12, 27, 27], ![102, 138, 150, 330, 330], 6544985/10^8, 203853842/10^8⟩
theorem cell10711_ok : cell10711.linearCheck = true ∨ cell10711.check = true :=
  Or.inl (by decide +kernel)

def cell10712 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 22, 24], ![102, 138, 162, 270, 294], 6544985/10^8, 307812683/10^8⟩
theorem cell10712_ok : cell10712.linearCheck = true ∨ cell10712.check = true :=
  Or.inl (by decide +kernel)

def cell10713 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 22, 25], ![102, 138, 162, 270, 306], 6544985/10^8, 294783964/10^8⟩
theorem cell10713_ok : cell10713.linearCheck = true ∨ cell10713.check = true :=
  Or.inl (by decide +kernel)

def cell10714 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 23, 24], ![102, 138, 162, 282, 294], 6544985/10^8, 295554490/10^8⟩
theorem cell10714_ok : cell10714.linearCheck = true ∨ cell10714.check = true :=
  Or.inl (by decide +kernel)

def cell10715 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 23, 25], ![102, 138, 162, 282, 306], 6544985/10^8, 282545464/10^8⟩
theorem cell10715_ok : cell10715.linearCheck = true ∨ cell10715.check = true :=
  Or.inl (by decide +kernel)

def cell10716 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 24, 24], ![102, 138, 162, 294, 294], 6544985/10^8, 282844209/10^8⟩
theorem cell10716_ok : cell10716.linearCheck = true ∨ cell10716.check = true :=
  Or.inl (by decide +kernel)

def cell10717 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 24, 25], ![102, 138, 162, 294, 306], 6544985/10^8, 269851084/10^8⟩
theorem cell10717_ok : cell10717.linearCheck = true ∨ cell10717.check = true :=
  Or.inr (by decide +kernel)

def cell10718 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 26, 27], ![102, 138, 162, 318, 330], 6544985/10^8, 217757360/10^8⟩
theorem cell10718_ok : cell10718.linearCheck = true ∨ cell10718.check = true :=
  Or.inr (by decide +kernel)

def cell10719 : QuadraticCell :=
  ⟨48, ![8, 11, 13, 27, 27], ![102, 138, 162, 330, 330], 6544985/10^8, 204825289/10^8⟩
theorem cell10719_ok : cell10719.linearCheck = true ∨ cell10719.check = true :=
  Or.inl (by decide +kernel)

def cell10720 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 22, 24], ![102, 138, 174, 270, 294], 6544985/10^8, 307519099/10^8⟩
theorem cell10720_ok : cell10720.linearCheck = true ∨ cell10720.check = true :=
  Or.inl (by decide +kernel)

def cell10721 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 22, 25], ![102, 138, 174, 270, 306], 6544985/10^8, 294553222/10^8⟩
theorem cell10721_ok : cell10721.linearCheck = true ∨ cell10721.check = true :=
  Or.inl (by decide +kernel)

def cell10722 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 22, 26], ![102, 138, 174, 270, 318], 6544985/10^8, 281472738/10^8⟩
theorem cell10722_ok : cell10722.linearCheck = true ∨ cell10722.check = true :=
  Or.inl (by decide +kernel)

def cell10723 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 22, 27], ![102, 138, 174, 270, 330], 6544985/10^8, 268501066/10^8⟩
theorem cell10723_ok : cell10723.linearCheck = true ∨ cell10723.check = true :=
  Or.inr (by decide +kernel)

def cell10724 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 23, 24], ![102, 138, 174, 282, 294], 6544985/10^8, 295470407/10^8⟩
theorem cell10724_ok : cell10724.linearCheck = true ∨ cell10724.check = true :=
  Or.inl (by decide +kernel)

def cell10725 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 23, 25], ![102, 138, 174, 282, 306], 6544985/10^8, 282536566/10^8⟩
theorem cell10725_ok : cell10725.linearCheck = true ∨ cell10725.check = true :=
  Or.inl (by decide +kernel)

def cell10726 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 23, 26], ![102, 138, 174, 282, 318], 6544985/10^8, 269459402/10^8⟩
theorem cell10726_ok : cell10726.linearCheck = true ∨ cell10726.check = true :=
  Or.inr (by decide +kernel)

def cell10727 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 24, 24], ![102, 138, 174, 294, 294], 6544985/10^8, 282912921/10^8⟩
theorem cell10727_ok : cell10727.linearCheck = true ∨ cell10727.check = true :=
  Or.inl (by decide +kernel)

def cell10728 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 24, 25], ![102, 138, 174, 294, 306], 6544985/10^8, 270005831/10^8⟩
theorem cell10728_ok : cell10728.linearCheck = true ∨ cell10728.check = true :=
  Or.inr (by decide +kernel)

def cell10729 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 26, 27], ![102, 138, 174, 318, 330], 6544985/10^8, 217949097/10^8⟩
theorem cell10729_ok : cell10729.linearCheck = true ∨ cell10729.check = true :=
  Or.inr (by decide +kernel)

def cell10730 : QuadraticCell :=
  ⟨48, ![8, 11, 14, 27, 27], ![102, 138, 174, 330, 330], 6544985/10^8, 204920163/10^8⟩
theorem cell10730_ok : cell10730.linearCheck = true ∨ cell10730.check = true :=
  Or.inl (by decide +kernel)

def cell10731 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 22, 24], ![102, 138, 186, 270, 294], 6544985/10^8, 306071133/10^8⟩
theorem cell10731_ok : cell10731.linearCheck = true ∨ cell10731.check = true :=
  Or.inl (by decide +kernel)

def cell10732 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 22, 25], ![102, 138, 186, 270, 306], 6544985/10^8, 293192279/10^8⟩
theorem cell10732_ok : cell10732.linearCheck = true ∨ cell10732.check = true :=
  Or.inl (by decide +kernel)

def cell10733 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 22, 26], ![102, 138, 186, 270, 318], 6544985/10^8, 280127972/10^8⟩
theorem cell10733_ok : cell10733.linearCheck = true ∨ cell10733.check = true :=
  Or.inl (by decide +kernel)

def cell10734 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 23, 24], ![102, 138, 186, 282, 294], 6544985/10^8, 294253982/10^8⟩
theorem cell10734_ok : cell10734.linearCheck = true ∨ cell10734.check = true :=
  Or.inl (by decide +kernel)

def cell10735 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 23, 25], ![102, 138, 186, 282, 306], 6544985/10^8, 281421615/10^8⟩
theorem cell10735_ok : cell10735.linearCheck = true ∨ cell10735.check = true :=
  Or.inl (by decide +kernel)

def cell10736 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 24, 24], ![102, 138, 186, 294, 294], 6544985/10^8, 281874657/10^8⟩
theorem cell10736_ok : cell10736.linearCheck = true ∨ cell10736.check = true :=
  Or.inl (by decide +kernel)

def cell10737 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 26, 27], ![102, 138, 186, 318, 330], 6544985/10^8, 217213909/10^8⟩
theorem cell10737_ok : cell10737.linearCheck = true ∨ cell10737.check = true :=
  Or.inr (by decide +kernel)

def cell10738 : QuadraticCell :=
  ⟨48, ![8, 11, 15, 27, 27], ![102, 138, 186, 330, 330], 6544985/10^8, 204138058/10^8⟩
theorem cell10738_ok : cell10738.linearCheck = true ∨ cell10738.check = true :=
  Or.inl (by decide +kernel)

def cell10739 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 22, 24], ![102, 138, 198, 270, 294], 6544985/10^8, 303477307/10^8⟩
theorem cell10739_ok : cell10739.linearCheck = true ∨ cell10739.check = true :=
  Or.inl (by decide +kernel)

def cell10740 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 22, 25], ![102, 138, 198, 270, 306], 6544985/10^8, 290708800/10^8⟩
theorem cell10740_ok : cell10740.linearCheck = true ∨ cell10740.check = true :=
  Or.inl (by decide +kernel)

def cell10741 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 23, 24], ![102, 138, 198, 282, 294], 6544985/10^8, 291912085/10^8⟩
theorem cell10741_ok : cell10741.linearCheck = true ∨ cell10741.check = true :=
  Or.inl (by decide +kernel)

def cell10742 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 23, 25], ![102, 138, 198, 282, 306], 6544985/10^8, 279206627/10^8⟩
theorem cell10742_ok : cell10742.linearCheck = true ∨ cell10742.check = true :=
  Or.inl (by decide +kernel)

def cell10743 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 24, 24], ![102, 138, 198, 294, 294], 6544985/10^8, 279735025/10^8⟩
theorem cell10743_ok : cell10743.linearCheck = true ∨ cell10743.check = true :=
  Or.inl (by decide +kernel)

def cell10744 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 24, 29], ![102, 138, 198, 294, 354], 6544985/10^8, 215451635/10^8⟩
theorem cell10744_ok : cell10744.linearCheck = true ∨ cell10744.check = true :=
  Or.inr (by decide +kernel)

def cell10745 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 25, 28], ![102, 138, 198, 306, 342], 6544985/10^8, 215466713/10^8⟩
theorem cell10745_ok : cell10745.linearCheck = true ∨ cell10745.check = true :=
  Or.inr (by decide +kernel)

def cell10746 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 25, 29], ![102, 138, 198, 306, 354], 6544985/10^8, 202797693/10^8⟩
theorem cell10746_ok : cell10746.linearCheck = true ∨ cell10746.check = true :=
  Or.inl (by decide +kernel)

def cell10747 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 26, 27], ![102, 138, 198, 318, 330], 6544985/10^8, 215555010/10^8⟩
theorem cell10747_ok : cell10747.linearCheck = true ∨ cell10747.check = true :=
  Or.inr (by decide +kernel)

def cell10748 : QuadraticCell :=
  ⟨48, ![8, 11, 16, 27, 27], ![102, 138, 198, 330, 330], 6544985/10^8, 202482329/10^8⟩
theorem cell10748_ok : cell10748.linearCheck = true ∨ cell10748.check = true :=
  Or.inl (by decide +kernel)

def cell10749 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 22, 24], ![102, 138, 210, 270, 294], 6544985/10^8, 299753002/10^8⟩
theorem cell10749_ok : cell10749.linearCheck = true ∨ cell10749.check = true :=
  Or.inl (by decide +kernel)

def cell10750 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 22, 25], ![102, 138, 210, 270, 306], 6544985/10^8, 287116866/10^8⟩
theorem cell10750_ok : cell10750.linearCheck = true ∨ cell10750.check = true :=
  Or.inl (by decide +kernel)

def cell10751 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 23, 24], ![102, 138, 210, 282, 294], 6544985/10^8, 288458016/10^8⟩
theorem cell10751_ok : cell10751.linearCheck = true ∨ cell10751.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell10368, cell10369, cell10370, cell10371, cell10372, cell10373, cell10374, cell10375, cell10376, cell10377, cell10378, cell10379]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10368_ok
  · exact cell10369_ok
  · exact cell10370_ok
  · exact cell10371_ok
  · exact cell10372_ok
  · exact cell10373_ok
  · exact cell10374_ok
  · exact cell10375_ok
  · exact cell10376_ok
  · exact cell10377_ok
  · exact cell10378_ok
  · exact cell10379_ok

def part1 : List QuadraticCell := [cell10380, cell10381, cell10382, cell10383, cell10384, cell10385, cell10386, cell10387, cell10388, cell10389, cell10390, cell10391]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10380_ok
  · exact cell10381_ok
  · exact cell10382_ok
  · exact cell10383_ok
  · exact cell10384_ok
  · exact cell10385_ok
  · exact cell10386_ok
  · exact cell10387_ok
  · exact cell10388_ok
  · exact cell10389_ok
  · exact cell10390_ok
  · exact cell10391_ok

def part2 : List QuadraticCell := [cell10392, cell10393, cell10394, cell10395, cell10396, cell10397, cell10398, cell10399, cell10400, cell10401, cell10402, cell10403]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10392_ok
  · exact cell10393_ok
  · exact cell10394_ok
  · exact cell10395_ok
  · exact cell10396_ok
  · exact cell10397_ok
  · exact cell10398_ok
  · exact cell10399_ok
  · exact cell10400_ok
  · exact cell10401_ok
  · exact cell10402_ok
  · exact cell10403_ok

def part3 : List QuadraticCell := [cell10404, cell10405, cell10406, cell10407, cell10408, cell10409, cell10410, cell10411, cell10412, cell10413, cell10414, cell10415]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10404_ok
  · exact cell10405_ok
  · exact cell10406_ok
  · exact cell10407_ok
  · exact cell10408_ok
  · exact cell10409_ok
  · exact cell10410_ok
  · exact cell10411_ok
  · exact cell10412_ok
  · exact cell10413_ok
  · exact cell10414_ok
  · exact cell10415_ok

def part4 : List QuadraticCell := [cell10416, cell10417, cell10418, cell10419, cell10420, cell10421, cell10422, cell10423, cell10424, cell10425, cell10426, cell10427]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10416_ok
  · exact cell10417_ok
  · exact cell10418_ok
  · exact cell10419_ok
  · exact cell10420_ok
  · exact cell10421_ok
  · exact cell10422_ok
  · exact cell10423_ok
  · exact cell10424_ok
  · exact cell10425_ok
  · exact cell10426_ok
  · exact cell10427_ok

def part5 : List QuadraticCell := [cell10428, cell10429, cell10430, cell10431, cell10432, cell10433, cell10434, cell10435, cell10436, cell10437, cell10438, cell10439]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10428_ok
  · exact cell10429_ok
  · exact cell10430_ok
  · exact cell10431_ok
  · exact cell10432_ok
  · exact cell10433_ok
  · exact cell10434_ok
  · exact cell10435_ok
  · exact cell10436_ok
  · exact cell10437_ok
  · exact cell10438_ok
  · exact cell10439_ok

def part6 : List QuadraticCell := [cell10440, cell10441, cell10442, cell10443, cell10444, cell10445, cell10446, cell10447, cell10448, cell10449, cell10450, cell10451]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10440_ok
  · exact cell10441_ok
  · exact cell10442_ok
  · exact cell10443_ok
  · exact cell10444_ok
  · exact cell10445_ok
  · exact cell10446_ok
  · exact cell10447_ok
  · exact cell10448_ok
  · exact cell10449_ok
  · exact cell10450_ok
  · exact cell10451_ok

def part7 : List QuadraticCell := [cell10452, cell10453, cell10454, cell10455, cell10456, cell10457, cell10458, cell10459, cell10460, cell10461, cell10462, cell10463]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10452_ok
  · exact cell10453_ok
  · exact cell10454_ok
  · exact cell10455_ok
  · exact cell10456_ok
  · exact cell10457_ok
  · exact cell10458_ok
  · exact cell10459_ok
  · exact cell10460_ok
  · exact cell10461_ok
  · exact cell10462_ok
  · exact cell10463_ok

def part8 : List QuadraticCell := [cell10464, cell10465, cell10466, cell10467, cell10468, cell10469, cell10470, cell10471, cell10472, cell10473, cell10474, cell10475]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10464_ok
  · exact cell10465_ok
  · exact cell10466_ok
  · exact cell10467_ok
  · exact cell10468_ok
  · exact cell10469_ok
  · exact cell10470_ok
  · exact cell10471_ok
  · exact cell10472_ok
  · exact cell10473_ok
  · exact cell10474_ok
  · exact cell10475_ok

def part9 : List QuadraticCell := [cell10476, cell10477, cell10478, cell10479, cell10480, cell10481, cell10482, cell10483, cell10484, cell10485, cell10486, cell10487]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10476_ok
  · exact cell10477_ok
  · exact cell10478_ok
  · exact cell10479_ok
  · exact cell10480_ok
  · exact cell10481_ok
  · exact cell10482_ok
  · exact cell10483_ok
  · exact cell10484_ok
  · exact cell10485_ok
  · exact cell10486_ok
  · exact cell10487_ok

def part10 : List QuadraticCell := [cell10488, cell10489, cell10490, cell10491, cell10492, cell10493, cell10494, cell10495, cell10496, cell10497, cell10498, cell10499]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10488_ok
  · exact cell10489_ok
  · exact cell10490_ok
  · exact cell10491_ok
  · exact cell10492_ok
  · exact cell10493_ok
  · exact cell10494_ok
  · exact cell10495_ok
  · exact cell10496_ok
  · exact cell10497_ok
  · exact cell10498_ok
  · exact cell10499_ok

def part11 : List QuadraticCell := [cell10500, cell10501, cell10502, cell10503, cell10504, cell10505, cell10506, cell10507, cell10508, cell10509, cell10510, cell10511]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10500_ok
  · exact cell10501_ok
  · exact cell10502_ok
  · exact cell10503_ok
  · exact cell10504_ok
  · exact cell10505_ok
  · exact cell10506_ok
  · exact cell10507_ok
  · exact cell10508_ok
  · exact cell10509_ok
  · exact cell10510_ok
  · exact cell10511_ok

def part12 : List QuadraticCell := [cell10512, cell10513, cell10514, cell10515, cell10516, cell10517, cell10518, cell10519, cell10520, cell10521, cell10522, cell10523]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10512_ok
  · exact cell10513_ok
  · exact cell10514_ok
  · exact cell10515_ok
  · exact cell10516_ok
  · exact cell10517_ok
  · exact cell10518_ok
  · exact cell10519_ok
  · exact cell10520_ok
  · exact cell10521_ok
  · exact cell10522_ok
  · exact cell10523_ok

def part13 : List QuadraticCell := [cell10524, cell10525, cell10526, cell10527, cell10528, cell10529, cell10530, cell10531, cell10532, cell10533, cell10534, cell10535]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10524_ok
  · exact cell10525_ok
  · exact cell10526_ok
  · exact cell10527_ok
  · exact cell10528_ok
  · exact cell10529_ok
  · exact cell10530_ok
  · exact cell10531_ok
  · exact cell10532_ok
  · exact cell10533_ok
  · exact cell10534_ok
  · exact cell10535_ok

def part14 : List QuadraticCell := [cell10536, cell10537, cell10538, cell10539, cell10540, cell10541, cell10542, cell10543, cell10544, cell10545, cell10546, cell10547]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10536_ok
  · exact cell10537_ok
  · exact cell10538_ok
  · exact cell10539_ok
  · exact cell10540_ok
  · exact cell10541_ok
  · exact cell10542_ok
  · exact cell10543_ok
  · exact cell10544_ok
  · exact cell10545_ok
  · exact cell10546_ok
  · exact cell10547_ok

def part15 : List QuadraticCell := [cell10548, cell10549, cell10550, cell10551, cell10552, cell10553, cell10554, cell10555, cell10556, cell10557, cell10558, cell10559]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10548_ok
  · exact cell10549_ok
  · exact cell10550_ok
  · exact cell10551_ok
  · exact cell10552_ok
  · exact cell10553_ok
  · exact cell10554_ok
  · exact cell10555_ok
  · exact cell10556_ok
  · exact cell10557_ok
  · exact cell10558_ok
  · exact cell10559_ok

def part16 : List QuadraticCell := [cell10560, cell10561, cell10562, cell10563, cell10564, cell10565, cell10566, cell10567, cell10568, cell10569, cell10570, cell10571]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10560_ok
  · exact cell10561_ok
  · exact cell10562_ok
  · exact cell10563_ok
  · exact cell10564_ok
  · exact cell10565_ok
  · exact cell10566_ok
  · exact cell10567_ok
  · exact cell10568_ok
  · exact cell10569_ok
  · exact cell10570_ok
  · exact cell10571_ok

def part17 : List QuadraticCell := [cell10572, cell10573, cell10574, cell10575, cell10576, cell10577, cell10578, cell10579, cell10580, cell10581, cell10582, cell10583]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10572_ok
  · exact cell10573_ok
  · exact cell10574_ok
  · exact cell10575_ok
  · exact cell10576_ok
  · exact cell10577_ok
  · exact cell10578_ok
  · exact cell10579_ok
  · exact cell10580_ok
  · exact cell10581_ok
  · exact cell10582_ok
  · exact cell10583_ok

def part18 : List QuadraticCell := [cell10584, cell10585, cell10586, cell10587, cell10588, cell10589, cell10590, cell10591, cell10592, cell10593, cell10594, cell10595]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10584_ok
  · exact cell10585_ok
  · exact cell10586_ok
  · exact cell10587_ok
  · exact cell10588_ok
  · exact cell10589_ok
  · exact cell10590_ok
  · exact cell10591_ok
  · exact cell10592_ok
  · exact cell10593_ok
  · exact cell10594_ok
  · exact cell10595_ok

def part19 : List QuadraticCell := [cell10596, cell10597, cell10598, cell10599, cell10600, cell10601, cell10602, cell10603, cell10604, cell10605, cell10606, cell10607]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10596_ok
  · exact cell10597_ok
  · exact cell10598_ok
  · exact cell10599_ok
  · exact cell10600_ok
  · exact cell10601_ok
  · exact cell10602_ok
  · exact cell10603_ok
  · exact cell10604_ok
  · exact cell10605_ok
  · exact cell10606_ok
  · exact cell10607_ok

def part20 : List QuadraticCell := [cell10608, cell10609, cell10610, cell10611, cell10612, cell10613, cell10614, cell10615, cell10616, cell10617, cell10618, cell10619]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10608_ok
  · exact cell10609_ok
  · exact cell10610_ok
  · exact cell10611_ok
  · exact cell10612_ok
  · exact cell10613_ok
  · exact cell10614_ok
  · exact cell10615_ok
  · exact cell10616_ok
  · exact cell10617_ok
  · exact cell10618_ok
  · exact cell10619_ok

def part21 : List QuadraticCell := [cell10620, cell10621, cell10622, cell10623, cell10624, cell10625, cell10626, cell10627, cell10628, cell10629, cell10630, cell10631]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10620_ok
  · exact cell10621_ok
  · exact cell10622_ok
  · exact cell10623_ok
  · exact cell10624_ok
  · exact cell10625_ok
  · exact cell10626_ok
  · exact cell10627_ok
  · exact cell10628_ok
  · exact cell10629_ok
  · exact cell10630_ok
  · exact cell10631_ok

def part22 : List QuadraticCell := [cell10632, cell10633, cell10634, cell10635, cell10636, cell10637, cell10638, cell10639, cell10640, cell10641, cell10642, cell10643]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10632_ok
  · exact cell10633_ok
  · exact cell10634_ok
  · exact cell10635_ok
  · exact cell10636_ok
  · exact cell10637_ok
  · exact cell10638_ok
  · exact cell10639_ok
  · exact cell10640_ok
  · exact cell10641_ok
  · exact cell10642_ok
  · exact cell10643_ok

def part23 : List QuadraticCell := [cell10644, cell10645, cell10646, cell10647, cell10648, cell10649, cell10650, cell10651, cell10652, cell10653, cell10654, cell10655]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10644_ok
  · exact cell10645_ok
  · exact cell10646_ok
  · exact cell10647_ok
  · exact cell10648_ok
  · exact cell10649_ok
  · exact cell10650_ok
  · exact cell10651_ok
  · exact cell10652_ok
  · exact cell10653_ok
  · exact cell10654_ok
  · exact cell10655_ok

def part24 : List QuadraticCell := [cell10656, cell10657, cell10658, cell10659, cell10660, cell10661, cell10662, cell10663, cell10664, cell10665, cell10666, cell10667]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10656_ok
  · exact cell10657_ok
  · exact cell10658_ok
  · exact cell10659_ok
  · exact cell10660_ok
  · exact cell10661_ok
  · exact cell10662_ok
  · exact cell10663_ok
  · exact cell10664_ok
  · exact cell10665_ok
  · exact cell10666_ok
  · exact cell10667_ok

def part25 : List QuadraticCell := [cell10668, cell10669, cell10670, cell10671, cell10672, cell10673, cell10674, cell10675, cell10676, cell10677, cell10678, cell10679]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10668_ok
  · exact cell10669_ok
  · exact cell10670_ok
  · exact cell10671_ok
  · exact cell10672_ok
  · exact cell10673_ok
  · exact cell10674_ok
  · exact cell10675_ok
  · exact cell10676_ok
  · exact cell10677_ok
  · exact cell10678_ok
  · exact cell10679_ok

def part26 : List QuadraticCell := [cell10680, cell10681, cell10682, cell10683, cell10684, cell10685, cell10686, cell10687, cell10688, cell10689, cell10690, cell10691]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10680_ok
  · exact cell10681_ok
  · exact cell10682_ok
  · exact cell10683_ok
  · exact cell10684_ok
  · exact cell10685_ok
  · exact cell10686_ok
  · exact cell10687_ok
  · exact cell10688_ok
  · exact cell10689_ok
  · exact cell10690_ok
  · exact cell10691_ok

def part27 : List QuadraticCell := [cell10692, cell10693, cell10694, cell10695, cell10696, cell10697, cell10698, cell10699, cell10700, cell10701, cell10702, cell10703]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10692_ok
  · exact cell10693_ok
  · exact cell10694_ok
  · exact cell10695_ok
  · exact cell10696_ok
  · exact cell10697_ok
  · exact cell10698_ok
  · exact cell10699_ok
  · exact cell10700_ok
  · exact cell10701_ok
  · exact cell10702_ok
  · exact cell10703_ok

def part28 : List QuadraticCell := [cell10704, cell10705, cell10706, cell10707, cell10708, cell10709, cell10710, cell10711, cell10712, cell10713, cell10714, cell10715]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10704_ok
  · exact cell10705_ok
  · exact cell10706_ok
  · exact cell10707_ok
  · exact cell10708_ok
  · exact cell10709_ok
  · exact cell10710_ok
  · exact cell10711_ok
  · exact cell10712_ok
  · exact cell10713_ok
  · exact cell10714_ok
  · exact cell10715_ok

def part29 : List QuadraticCell := [cell10716, cell10717, cell10718, cell10719, cell10720, cell10721, cell10722, cell10723, cell10724, cell10725, cell10726, cell10727]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10716_ok
  · exact cell10717_ok
  · exact cell10718_ok
  · exact cell10719_ok
  · exact cell10720_ok
  · exact cell10721_ok
  · exact cell10722_ok
  · exact cell10723_ok
  · exact cell10724_ok
  · exact cell10725_ok
  · exact cell10726_ok
  · exact cell10727_ok

def part30 : List QuadraticCell := [cell10728, cell10729, cell10730, cell10731, cell10732, cell10733, cell10734, cell10735, cell10736, cell10737, cell10738, cell10739]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10728_ok
  · exact cell10729_ok
  · exact cell10730_ok
  · exact cell10731_ok
  · exact cell10732_ok
  · exact cell10733_ok
  · exact cell10734_ok
  · exact cell10735_ok
  · exact cell10736_ok
  · exact cell10737_ok
  · exact cell10738_ok
  · exact cell10739_ok

def part31 : List QuadraticCell := [cell10740, cell10741, cell10742, cell10743, cell10744, cell10745, cell10746, cell10747, cell10748, cell10749, cell10750, cell10751]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10740_ok
  · exact cell10741_ok
  · exact cell10742_ok
  · exact cell10743_ok
  · exact cell10744_ok
  · exact cell10745_ok
  · exact cell10746_ok
  · exact cell10747_ok
  · exact cell10748_ok
  · exact cell10749_ok
  · exact cell10750_ok
  · exact cell10751_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles48_10368_10752
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_10368_10752.all_physical
