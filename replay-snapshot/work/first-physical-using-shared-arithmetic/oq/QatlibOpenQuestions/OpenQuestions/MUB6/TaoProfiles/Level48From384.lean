module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_384_768

def cell384 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 22, 23], ![6, 54, 102, 270, 282], 6544985/10^8, 219869753/10^8⟩
theorem cell384_ok : cell384.linearCheck = true ∨ cell384.check = true :=
  Or.inr (by decide +kernel)

def cell385 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 23, 23], ![6, 54, 102, 282, 282], 6544985/10^8, 208469994/10^8⟩
theorem cell385_ok : cell385.linearCheck = true ∨ cell385.check = true :=
  Or.inl (by decide +kernel)

def cell386 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 30, 32], ![6, 54, 102, 366, 390], 6544985/10^8, 217392525/10^8⟩
theorem cell386_ok : cell386.linearCheck = true ∨ cell386.check = true :=
  Or.inr (by decide +kernel)

def cell387 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 32, 35], ![6, 54, 102, 390, 426], 6544985/10^8, 278950289/10^8⟩
theorem cell387_ok : cell387.linearCheck = true ∨ cell387.check = true :=
  Or.inl (by decide +kernel)

def cell388 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 33, 34], ![6, 54, 102, 402, 414], 6544985/10^8, 278540834/10^8⟩
theorem cell388_ok : cell388.linearCheck = true ∨ cell388.check = true :=
  Or.inl (by decide +kernel)

def cell389 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 33, 35], ![6, 54, 102, 402, 426], 6544985/10^8, 291619700/10^8⟩
theorem cell389_ok : cell389.linearCheck = true ∨ cell389.check = true :=
  Or.inl (by decide +kernel)

def cell390 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 34, 34], ![6, 54, 102, 414, 414], 6544985/10^8, 291540189/10^8⟩
theorem cell390_ok : cell390.linearCheck = true ∨ cell390.check = true :=
  Or.inl (by decide +kernel)

def cell391 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 34, 35], ![6, 54, 102, 414, 426], 6544985/10^8, 304617814/10^8⟩
theorem cell391_ok : cell391.linearCheck = true ∨ cell391.check = true :=
  Or.inl (by decide +kernel)

def cell392 : QuadraticCell :=
  ⟨48, ![0, 4, 8, 35, 35], ![6, 54, 102, 426, 426], 6544985/10^8, 317695686/10^8⟩
theorem cell392_ok : cell392.linearCheck = true ∨ cell392.check = true :=
  Or.inl (by decide +kernel)

def cell393 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 20, 20], ![6, 54, 114, 246, 246], 6544985/10^8, 280288647/10^8⟩
theorem cell393_ok : cell393.linearCheck = true ∨ cell393.check = true :=
  Or.inl (by decide +kernel)

def cell394 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 22, 23], ![6, 54, 114, 270, 282], 6544985/10^8, 217184474/10^8⟩
theorem cell394_ok : cell394.linearCheck = true ∨ cell394.check = true :=
  Or.inr (by decide +kernel)

def cell395 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 23, 23], ![6, 54, 114, 282, 282], 6544985/10^8, 205420440/10^8⟩
theorem cell395_ok : cell395.linearCheck = true ∨ cell395.check = true :=
  Or.inl (by decide +kernel)

def cell396 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 30, 32], ![6, 54, 114, 366, 390], 6544985/10^8, 205072626/10^8⟩
theorem cell396_ok : cell396.linearCheck = true ∨ cell396.check = true :=
  Or.inl (by decide +kernel)

def cell397 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 30, 33], ![6, 54, 114, 366, 402], 6544985/10^8, 217392525/10^8⟩
theorem cell397_ok : cell397.linearCheck = true ∨ cell397.check = true :=
  Or.inr (by decide +kernel)

def cell398 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 31, 32], ![6, 54, 114, 378, 390], 6544985/10^8, 215887891/10^8⟩
theorem cell398_ok : cell398.linearCheck = true ∨ cell398.check = true :=
  Or.inr (by decide +kernel)

def cell399 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 33, 35], ![6, 54, 114, 402, 426], 6544985/10^8, 278950289/10^8⟩
theorem cell399_ok : cell399.linearCheck = true ∨ cell399.check = true :=
  Or.inl (by decide +kernel)

def cell400 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 34, 34], ![6, 54, 114, 414, 414], 6544985/10^8, 278851508/10^8⟩
theorem cell400_ok : cell400.linearCheck = true ∨ cell400.check = true :=
  Or.inl (by decide +kernel)

def cell401 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 34, 35], ![6, 54, 114, 414, 426], 6544985/10^8, 291931412/10^8⟩
theorem cell401_ok : cell401.linearCheck = true ∨ cell401.check = true :=
  Or.inl (by decide +kernel)

def cell402 : QuadraticCell :=
  ⟨48, ![0, 4, 9, 35, 35], ![6, 54, 114, 426, 426], 6544985/10^8, 305011378/10^8⟩
theorem cell402_ok : cell402.linearCheck = true ∨ cell402.check = true :=
  Or.inl (by decide +kernel)

def cell403 : QuadraticCell :=
  ⟨48, ![0, 4, 12, 16, 37], ![6, 54, 150, 198, 450], 6544985/10^8, 281709590/10^8⟩
theorem cell403_ok : cell403.linearCheck = true ∨ cell403.check = true :=
  Or.inl (by decide +kernel)

def cell404 : QuadraticCell :=
  ⟨48, ![0, 4, 12, 16, 38], ![6, 54, 150, 198, 462], 6544985/10^8, 294278569/10^8⟩
theorem cell404_ok : cell404.linearCheck = true ∨ cell404.check = true :=
  Or.inl (by decide +kernel)

def cell405 : QuadraticCell :=
  ⟨48, ![0, 4, 12, 16, 39], ![6, 54, 150, 198, 474], 6544985/10^8, 307230451/10^8⟩
theorem cell405_ok : cell405.linearCheck = true ∨ cell405.check = true :=
  Or.inl (by decide +kernel)

def cell406 : QuadraticCell :=
  ⟨48, ![0, 4, 12, 17, 38], ![6, 54, 150, 210, 462], 6544985/10^8, 281293612/10^8⟩
theorem cell406_ok : cell406.linearCheck = true ∨ cell406.check = true :=
  Or.inl (by decide +kernel)

def cell407 : QuadraticCell :=
  ⟨48, ![0, 4, 12, 17, 39], ![6, 54, 150, 210, 474], 6544985/10^8, 294255374/10^8⟩
theorem cell407_ok : cell407.linearCheck = true ∨ cell407.check = true :=
  Or.inl (by decide +kernel)

def cell408 : QuadraticCell :=
  ⟨48, ![0, 4, 13, 16, 38], ![6, 54, 162, 198, 462], 6544985/10^8, 282304763/10^8⟩
theorem cell408_ok : cell408.linearCheck = true ∨ cell408.check = true :=
  Or.inl (by decide +kernel)

def cell409 : QuadraticCell :=
  ⟨48, ![0, 4, 13, 16, 39], ![6, 54, 162, 198, 474], 6544985/10^8, 295222134/10^8⟩
theorem cell409_ok : cell409.linearCheck = true ∨ cell409.check = true :=
  Or.inl (by decide +kernel)

def cell410 : QuadraticCell :=
  ⟨48, ![0, 4, 13, 17, 39], ![6, 54, 162, 210, 474], 6544985/10^8, 282220024/10^8⟩
theorem cell410_ok : cell410.linearCheck = true ∨ cell410.check = true :=
  Or.inl (by decide +kernel)

def cell411 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 14, 36], ![6, 54, 174, 174, 438], 6544985/10^8, 271515247/10^8⟩
theorem cell411_ok : cell411.linearCheck = true ∨ cell411.check = true :=
  Or.inr (by decide +kernel)

def cell412 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 14, 37], ![6, 54, 174, 174, 450], 6544985/10^8, 283284957/10^8⟩
theorem cell412_ok : cell412.linearCheck = true ∨ cell412.check = true :=
  Or.inl (by decide +kernel)

def cell413 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 14, 38], ![6, 54, 174, 174, 462], 6544985/10^8, 295767289/10^8⟩
theorem cell413_ok : cell413.linearCheck = true ∨ cell413.check = true :=
  Or.inl (by decide +kernel)

def cell414 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 14, 39], ![6, 54, 174, 174, 474], 6544985/10^8, 308675596/10^8⟩
theorem cell414_ok : cell414.linearCheck = true ∨ cell414.check = true :=
  Or.inl (by decide +kernel)

def cell415 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 15, 38], ![6, 54, 174, 186, 462], 6544985/10^8, 282874813/10^8⟩
theorem cell415_ok : cell415.linearCheck = true ∨ cell415.check = true :=
  Or.inl (by decide +kernel)

def cell416 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 15, 39], ![6, 54, 174, 186, 474], 6544985/10^8, 295767289/10^8⟩
theorem cell416_ok : cell416.linearCheck = true ∨ cell416.check = true :=
  Or.inl (by decide +kernel)

def cell417 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 16, 39], ![6, 54, 174, 198, 474], 6544985/10^8, 282695110/10^8⟩
theorem cell417_ok : cell417.linearCheck = true ∨ cell417.check = true :=
  Or.inl (by decide +kernel)

def cell418 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 16, 40], ![6, 54, 174, 198, 486], 6544985/10^8, 295767289/10^8⟩
theorem cell418_ok : cell418.linearCheck = true ∨ cell418.check = true :=
  Or.inl (by decide +kernel)

def cell419 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 16, 41], ![6, 54, 174, 198, 498], 6544985/10^8, 308790515/10^8⟩
theorem cell419_ok : cell419.linearCheck = true ∨ cell419.check = true :=
  Or.inl (by decide +kernel)

def cell420 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 17, 34], ![6, 54, 174, 210, 414], 6544985/10^8, 212760785/10^8⟩
theorem cell420_ok : cell420.linearCheck = true ∨ cell420.check = true :=
  Or.inr (by decide +kernel)

def cell421 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 17, 40], ![6, 54, 174, 210, 486], 6544985/10^8, 282749362/10^8⟩
theorem cell421_ok : cell421.linearCheck = true ∨ cell421.check = true :=
  Or.inl (by decide +kernel)

def cell422 : QuadraticCell :=
  ⟨48, ![0, 4, 14, 17, 41], ![6, 54, 174, 210, 498], 6544985/10^8, 295767289/10^8⟩
theorem cell422_ok : cell422.linearCheck = true ∨ cell422.check = true :=
  Or.inl (by decide +kernel)

def cell423 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 15, 39], ![6, 54, 186, 186, 474], 6544985/10^8, 282874813/10^8⟩
theorem cell423_ok : cell423.linearCheck = true ∨ cell423.check = true :=
  Or.inl (by decide +kernel)

def cell424 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 16, 34], ![6, 54, 186, 198, 414], 6544985/10^8, 213321652/10^8⟩
theorem cell424_ok : cell424.linearCheck = true ∨ cell424.check = true :=
  Or.inr (by decide +kernel)

def cell425 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 16, 40], ![6, 54, 186, 198, 486], 6544985/10^8, 282874813/10^8⟩
theorem cell425_ok : cell425.linearCheck = true ∨ cell425.check = true :=
  Or.inl (by decide +kernel)

def cell426 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 16, 41], ![6, 54, 186, 198, 498], 6544985/10^8, 295906924/10^8⟩
theorem cell426_ok : cell426.linearCheck = true ∨ cell426.check = true :=
  Or.inl (by decide +kernel)

def cell427 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 17, 34], ![6, 54, 186, 210, 414], 6544985/10^8, 200253313/10^8⟩
theorem cell427_ok : cell427.linearCheck = true ∨ cell427.check = true :=
  Or.inl (by decide +kernel)

def cell428 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 17, 35], ![6, 54, 186, 210, 426], 6544985/10^8, 209302530/10^8⟩
theorem cell428_ok : cell428.linearCheck = true ∨ cell428.check = true :=
  Or.inl (by decide +kernel)

def cell429 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 17, 36], ![6, 54, 186, 210, 438], 6544985/10^8, 219834968/10^8⟩
theorem cell429_ok : cell429.linearCheck = true ∨ cell429.check = true :=
  Or.inr (by decide +kernel)

def cell430 : QuadraticCell :=
  ⟨48, ![0, 4, 15, 17, 41], ![6, 54, 186, 210, 498], 6544985/10^8, 282874813/10^8⟩
theorem cell430_ok : cell430.linearCheck = true ∨ cell430.check = true :=
  Or.inl (by decide +kernel)

def cell431 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 16, 34], ![6, 54, 198, 198, 414], 6544985/10^8, 200448685/10^8⟩
theorem cell431_ok : cell431.linearCheck = true ∨ cell431.check = true :=
  Or.inl (by decide +kernel)

def cell432 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 16, 35], ![6, 54, 198, 198, 426], 6544985/10^8, 209419008/10^8⟩
theorem cell432_ok : cell432.linearCheck = true ∨ cell432.check = true :=
  Or.inl (by decide +kernel)

def cell433 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 16, 36], ![6, 54, 198, 198, 438], 6544985/10^8, 219889327/10^8⟩
theorem cell433_ok : cell433.linearCheck = true ∨ cell433.check = true :=
  Or.inr (by decide +kernel)

def cell434 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 16, 41], ![6, 54, 198, 198, 498], 6544985/10^8, 282841199/10^8⟩
theorem cell434_ok : cell434.linearCheck = true ∨ cell434.check = true :=
  Or.inl (by decide +kernel)

def cell435 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 17, 34], ![6, 54, 198, 210, 414], 6544985/10^8, 187387874/10^8⟩
theorem cell435_ok : cell435.linearCheck = true ∨ cell435.check = true :=
  Or.inl (by decide +kernel)

def cell436 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 17, 35], ![6, 54, 198, 210, 426], 6544985/10^8, 196338700/10^8⟩
theorem cell436_ok : cell436.linearCheck = true ∨ cell436.check = true :=
  Or.inl (by decide +kernel)

def cell437 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 17, 36], ![6, 54, 198, 210, 438], 6544985/10^8, 206814870/10^8⟩
theorem cell437_ok : cell437.linearCheck = true ∨ cell437.check = true :=
  Or.inl (by decide +kernel)

def cell438 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 17, 37], ![6, 54, 198, 210, 450], 6544985/10^8, 218431832/10^8⟩
theorem cell438_ok : cell438.linearCheck = true ∨ cell438.check = true :=
  Or.inr (by decide +kernel)

def cell439 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 18, 38], ![6, 54, 198, 222, 462], 6544985/10^8, 218056513/10^8⟩
theorem cell439_ok : cell439.linearCheck = true ∨ cell439.check = true :=
  Or.inr (by decide +kernel)

def cell440 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 19, 38], ![6, 54, 198, 234, 462], 6544985/10^8, 205830861/10^8⟩
theorem cell440_ok : cell440.linearCheck = true ∨ cell440.check = true :=
  Or.inl (by decide +kernel)

def cell441 : QuadraticCell :=
  ⟨48, ![0, 4, 16, 19, 39], ![6, 54, 198, 234, 474], 6544985/10^8, 218775342/10^8⟩
theorem cell441_ok : cell441.linearCheck = true ∨ cell441.check = true :=
  Or.inr (by decide +kernel)

def cell442 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 17, 34], ![6, 54, 210, 210, 414], 6544985/10^8, 174330035/10^8⟩
theorem cell442_ok : cell442.linearCheck = true ∨ cell442.check = true :=
  Or.inl (by decide +kernel)

def cell443 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 17, 35], ![6, 54, 210, 210, 426], 6544985/10^8, 183258438/10^8⟩
theorem cell443_ok : cell443.linearCheck = true ∨ cell443.check = true :=
  Or.inl (by decide +kernel)

def cell444 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 17, 36], ![6, 54, 210, 210, 438], 6544985/10^8, 193741245/10^8⟩
theorem cell444_ok : cell444.linearCheck = true ∨ cell444.check = true :=
  Or.inl (by decide +kernel)

def cell445 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 17, 37], ![6, 54, 210, 210, 450], 6544985/10^8, 205376207/10^8⟩
theorem cell445_ok : cell445.linearCheck = true ∨ cell445.check = true :=
  Or.inl (by decide +kernel)

def cell446 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 17, 38], ![6, 54, 210, 210, 462], 6544985/10^8, 217796578/10^8⟩
theorem cell446_ok : cell446.linearCheck = true ∨ cell446.check = true :=
  Or.inr (by decide +kernel)

def cell447 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 18, 38], ![6, 54, 210, 222, 462], 6544985/10^8, 205033376/10^8⟩
theorem cell447_ok : cell447.linearCheck = true ∨ cell447.check = true :=
  Or.inl (by decide +kernel)

def cell448 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 18, 39], ![6, 54, 210, 222, 474], 6544985/10^8, 217946796/10^8⟩
theorem cell448_ok : cell448.linearCheck = true ∨ cell448.check = true :=
  Or.inr (by decide +kernel)

def cell449 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 19, 38], ![6, 54, 210, 234, 462], 6544985/10^8, 192839132/10^8⟩
theorem cell449_ok : cell449.linearCheck = true ∨ cell449.check = true :=
  Or.inl (by decide +kernel)

def cell450 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 19, 39], ![6, 54, 210, 234, 474], 6544985/10^8, 205797699/10^8⟩
theorem cell450_ok : cell450.linearCheck = true ∨ cell450.check = true :=
  Or.inl (by decide +kernel)

def cell451 : QuadraticCell :=
  ⟨48, ![0, 4, 17, 19, 40], ![6, 54, 210, 234, 486], 6544985/10^8, 218878312/10^8⟩
theorem cell451_ok : cell451.linearCheck = true ∨ cell451.check = true :=
  Or.inr (by decide +kernel)

def cell452 : QuadraticCell :=
  ⟨48, ![0, 4, 19, 21, 44], ![6, 54, 234, 258, 534], 6544985/10^8, 221549575/10^8⟩
theorem cell452_ok : cell452.linearCheck = true ∨ cell452.check = true :=
  Or.inr (by decide +kernel)

def cell453 : QuadraticCell :=
  ⟨48, ![0, 4, 29, 31, 44], ![6, 54, 354, 378, 534], 6544985/10^8, 275177001/10^8⟩
theorem cell453_ok : cell453.linearCheck = true ∨ cell453.check = true :=
  Or.inr (by decide +kernel)

def cell454 : QuadraticCell :=
  ⟨48, ![0, 4, 29, 31, 45], ![6, 54, 354, 378, 546], 6544985/10^8, 274123426/10^8⟩
theorem cell454_ok : cell454.linearCheck = true ∨ cell454.check = true :=
  Or.inr (by decide +kernel)

def cell455 : QuadraticCell :=
  ⟨48, ![0, 4, 29, 31, 46], ![6, 54, 354, 378, 558], 6544985/10^8, 271985426/10^8⟩
theorem cell455_ok : cell455.linearCheck = true ∨ cell455.check = true :=
  Or.inr (by decide +kernel)

def cell456 : QuadraticCell :=
  ⟨48, ![0, 4, 30, 32, 46], ![6, 54, 366, 390, 558], 6544985/10^8, 297172882/10^8⟩
theorem cell456_ok : cell456.linearCheck = true ∨ cell456.check = true :=
  Or.inl (by decide +kernel)

def cell457 : QuadraticCell :=
  ⟨48, ![0, 4, 30, 32, 47], ![6, 54, 366, 390, 570], 6544985/10^8, 293659650/10^8⟩
theorem cell457_ok : cell457.linearCheck = true ∨ cell457.check = true :=
  Or.inl (by decide +kernel)

def cell458 : QuadraticCell :=
  ⟨48, ![0, 4, 30, 33, 46], ![6, 54, 366, 402, 558], 6544985/10^8, 310247336/10^8⟩
theorem cell458_ok : cell458.linearCheck = true ∨ cell458.check = true :=
  Or.inl (by decide +kernel)

def cell459 : QuadraticCell :=
  ⟨48, ![0, 4, 30, 33, 47], ![6, 54, 366, 402, 570], 6544985/10^8, 306739480/10^8⟩
theorem cell459_ok : cell459.linearCheck = true ∨ cell459.check = true :=
  Or.inl (by decide +kernel)

def cell460 : QuadraticCell :=
  ⟨48, ![0, 4, 31, 32, 46], ![6, 54, 378, 390, 558], 6544985/10^8, 309922214/10^8⟩
theorem cell460_ok : cell460.linearCheck = true ∨ cell460.check = true :=
  Or.inl (by decide +kernel)

def cell461 : QuadraticCell :=
  ⟨48, ![0, 4, 31, 32, 47], ![6, 54, 378, 390, 570], 6544985/10^8, 306275928/10^8⟩
theorem cell461_ok : cell461.linearCheck = true ∨ cell461.check = true :=
  Or.inl (by decide +kernel)

def cell462 : QuadraticCell :=
  ⟨48, ![0, 4, 31, 33, 46], ![6, 54, 378, 402, 558], 6544985/10^8, 322992278/10^8⟩
theorem cell462_ok : cell462.linearCheck = true ∨ cell462.check = true :=
  Or.inl (by decide +kernel)

def cell463 : QuadraticCell :=
  ⟨48, ![0, 4, 31, 33, 47], ![6, 54, 378, 402, 570], 6544985/10^8, 319356553/10^8⟩
theorem cell463_ok : cell463.linearCheck = true ∨ cell463.check = true :=
  Or.inl (by decide +kernel)

def cell464 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 18, 20], ![6, 66, 66, 222, 246], 6544985/10^8, 310029260/10^8⟩
theorem cell464_ok : cell464.linearCheck = true ∨ cell464.check = true :=
  Or.inl (by decide +kernel)

def cell465 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 18, 21], ![6, 66, 66, 222, 258], 6544985/10^8, 297365639/10^8⟩
theorem cell465_ok : cell465.linearCheck = true ∨ cell465.check = true :=
  Or.inl (by decide +kernel)

def cell466 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 19, 20], ![6, 66, 66, 234, 246], 6544985/10^8, 296949964/10^8⟩
theorem cell466_ok : cell466.linearCheck = true ∨ cell466.check = true :=
  Or.inl (by decide +kernel)

def cell467 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 19, 21], ![6, 66, 66, 234, 258], 6544985/10^8, 284285082/10^8⟩
theorem cell467_ok : cell467.linearCheck = true ∨ cell467.check = true :=
  Or.inl (by decide +kernel)

def cell468 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 20, 20], ![6, 66, 66, 246, 246], 6544985/10^8, 283961802/10^8⟩
theorem cell468_ok : cell468.linearCheck = true ∨ cell468.check = true :=
  Or.inl (by decide +kernel)

def cell469 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 20, 21], ![6, 66, 66, 246, 258], 6544985/10^8, 271315884/10^8⟩
theorem cell469_ok : cell469.linearCheck = true ∨ cell469.check = true :=
  Or.inr (by decide +kernel)

def cell470 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 21, 24], ![6, 66, 66, 258, 294], 6544985/10^8, 226130472/10^8⟩
theorem cell470_ok : cell470.linearCheck = true ∨ cell470.check = true :=
  Or.inr (by decide +kernel)

def cell471 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 21, 25], ![6, 66, 66, 258, 306], 6544985/10^8, 218136657/10^8⟩
theorem cell471_ok : cell471.linearCheck = true ∨ cell471.check = true :=
  Or.inr (by decide +kernel)

def cell472 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 22, 23], ![6, 66, 66, 270, 282], 6544985/10^8, 224140081/10^8⟩
theorem cell472_ok : cell472.linearCheck = true ∨ cell472.check = true :=
  Or.inr (by decide +kernel)

def cell473 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 22, 24], ![6, 66, 66, 270, 294], 6544985/10^8, 214726408/10^8⟩
theorem cell473_ok : cell473.linearCheck = true ∨ cell473.check = true :=
  Or.inr (by decide +kernel)

def cell474 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 22, 25], ![6, 66, 66, 270, 306], 6544985/10^8, 207056025/10^8⟩
theorem cell474_ok : cell474.linearCheck = true ∨ cell474.check = true :=
  Or.inl (by decide +kernel)

def cell475 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 23, 23], ![6, 66, 66, 282, 282], 6544985/10^8, 213598247/10^8⟩
theorem cell475_ok : cell475.linearCheck = true ∨ cell475.check = true :=
  Or.inr (by decide +kernel)

def cell476 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 23, 24], ![6, 66, 66, 282, 294], 6544985/10^8, 204529077/10^8⟩
theorem cell476_ok : cell476.linearCheck = true ∨ cell476.check = true :=
  Or.inl (by decide +kernel)

def cell477 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 23, 25], ![6, 66, 66, 282, 306], 6544985/10^8, 197300420/10^8⟩
theorem cell477_ok : cell477.linearCheck = true ∨ cell477.check = true :=
  Or.inl (by decide +kernel)

def cell478 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 28, 30], ![6, 66, 66, 342, 366], 6544985/10^8, 201218488/10^8⟩
theorem cell478_ok : cell478.linearCheck = true ∨ cell478.check = true :=
  Or.inl (by decide +kernel)

def cell479 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 28, 31], ![6, 66, 66, 342, 378], 6544985/10^8, 211450076/10^8⟩
theorem cell479_ok : cell479.linearCheck = true ∨ cell479.check = true :=
  Or.inl (by decide +kernel)

def cell480 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 29, 30], ![6, 66, 66, 354, 366], 6544985/10^8, 209052846/10^8⟩
theorem cell480_ok : cell480.linearCheck = true ∨ cell480.check = true :=
  Or.inl (by decide +kernel)

def cell481 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 29, 31], ![6, 66, 66, 354, 378], 6544985/10^8, 219672238/10^8⟩
theorem cell481_ok : cell481.linearCheck = true ∨ cell481.check = true :=
  Or.inr (by decide +kernel)

def cell482 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 30, 30], ![6, 66, 66, 366, 366], 6544985/10^8, 218612011/10^8⟩
theorem cell482_ok : cell482.linearCheck = true ∨ cell482.check = true :=
  Or.inr (by decide +kernel)

def cell483 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 32, 33], ![6, 66, 66, 390, 402], 6544985/10^8, 277613711/10^8⟩
theorem cell483_ok : cell483.linearCheck = true ∨ cell483.check = true :=
  Or.inr (by decide +kernel)

def cell484 : QuadraticCell :=
  ⟨48, ![0, 5, 5, 33, 33], ![6, 66, 66, 402, 402], 6544985/10^8, 290375543/10^8⟩
theorem cell484_ok : cell484.linearCheck = true ∨ cell484.check = true :=
  Or.inl (by decide +kernel)

def cell485 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 20, 20], ![6, 66, 78, 246, 246], 6544985/10^8, 286082098/10^8⟩
theorem cell485_ok : cell485.linearCheck = true ∨ cell485.check = true :=
  Or.inl (by decide +kernel)

def cell486 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 20, 21], ![6, 66, 78, 246, 258], 6544985/10^8, 273294739/10^8⟩
theorem cell486_ok : cell486.linearCheck = true ∨ cell486.check = true :=
  Or.inr (by decide +kernel)

def cell487 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 22, 23], ![6, 66, 78, 270, 282], 6544985/10^8, 225022216/10^8⟩
theorem cell487_ok : cell487.linearCheck = true ∨ cell487.check = true :=
  Or.inr (by decide +kernel)

def cell488 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 22, 24], ![6, 66, 78, 270, 294], 6544985/10^8, 215085276/10^8⟩
theorem cell488_ok : cell488.linearCheck = true ∨ cell488.check = true :=
  Or.inr (by decide +kernel)

def cell489 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 22, 25], ![6, 66, 78, 270, 306], 6544985/10^8, 206772709/10^8⟩
theorem cell489_ok : cell489.linearCheck = true ∨ cell489.check = true :=
  Or.inl (by decide +kernel)

def cell490 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 23, 23], ![6, 66, 78, 282, 282], 6544985/10^8, 214037641/10^8⟩
theorem cell490_ok : cell490.linearCheck = true ∨ cell490.check = true :=
  Or.inr (by decide +kernel)

def cell491 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 23, 24], ![6, 66, 78, 282, 294], 6544985/10^8, 204396839/10^8⟩
theorem cell491_ok : cell491.linearCheck = true ∨ cell491.check = true :=
  Or.inl (by decide +kernel)

def cell492 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 23, 25], ![6, 66, 78, 282, 306], 6544985/10^8, 196473637/10^8⟩
theorem cell492_ok : cell492.linearCheck = true ∨ cell492.check = true :=
  Or.inl (by decide +kernel)

def cell493 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 30, 30], ![6, 66, 78, 366, 366], 6544985/10^8, 209052846/10^8⟩
theorem cell493_ok : cell493.linearCheck = true ∨ cell493.check = true :=
  Or.inl (by decide +kernel)

def cell494 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 30, 31], ![6, 66, 78, 366, 378], 6544985/10^8, 219672238/10^8⟩
theorem cell494_ok : cell494.linearCheck = true ∨ cell494.check = true :=
  Or.inr (by decide +kernel)

def cell495 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 32, 34], ![6, 66, 78, 390, 414], 6544985/10^8, 280053324/10^8⟩
theorem cell495_ok : cell495.linearCheck = true ∨ cell495.check = true :=
  Or.inl (by decide +kernel)

def cell496 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 32, 35], ![6, 66, 78, 390, 426], 6544985/10^8, 293132925/10^8⟩
theorem cell496_ok : cell496.linearCheck = true ∨ cell496.check = true :=
  Or.inl (by decide +kernel)

def cell497 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 33, 33], ![6, 66, 78, 402, 402], 6544985/10^8, 279746094/10^8⟩
theorem cell497_ok : cell497.linearCheck = true ∨ cell497.check = true :=
  Or.inl (by decide +kernel)

def cell498 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 33, 34], ![6, 66, 78, 402, 414], 6544985/10^8, 292748304/10^8⟩
theorem cell498_ok : cell498.linearCheck = true ∨ cell498.check = true :=
  Or.inl (by decide +kernel)

def cell499 : QuadraticCell :=
  ⟨48, ![0, 5, 6, 33, 35], ![6, 66, 78, 402, 426], 6544985/10^8, 305825378/10^8⟩
theorem cell499_ok : cell499.linearCheck = true ∨ cell499.check = true :=
  Or.inl (by decide +kernel)

def cell500 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 20, 20], ![6, 66, 90, 246, 246], 6544985/10^8, 287092112/10^8⟩
theorem cell500_ok : cell500.linearCheck = true ∨ cell500.check = true :=
  Or.inl (by decide +kernel)

def cell501 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 20, 21], ![6, 66, 90, 246, 258], 6544985/10^8, 274190371/10^8⟩
theorem cell501_ok : cell501.linearCheck = true ∨ cell501.check = true :=
  Or.inr (by decide +kernel)

def cell502 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 22, 24], ![6, 66, 90, 270, 294], 6544985/10^8, 214527655/10^8⟩
theorem cell502_ok : cell502.linearCheck = true ∨ cell502.check = true :=
  Or.inr (by decide +kernel)

def cell503 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 22, 25], ![6, 66, 90, 270, 306], 6544985/10^8, 205605000/10^8⟩
theorem cell503_ok : cell503.linearCheck = true ∨ cell503.check = true :=
  Or.inl (by decide +kernel)

def cell504 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 23, 23], ![6, 66, 90, 282, 282], 6544985/10^8, 213564438/10^8⟩
theorem cell504_ok : cell504.linearCheck = true ∨ cell504.check = true :=
  Or.inr (by decide +kernel)

def cell505 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 23, 24], ![6, 66, 90, 282, 294], 6544985/10^8, 203389783/10^8⟩
theorem cell505_ok : cell505.linearCheck = true ∨ cell505.check = true :=
  Or.inl (by decide +kernel)

def cell506 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 23, 25], ![6, 66, 90, 282, 306], 6544985/10^8, 194805673/10^8⟩
theorem cell506_ok : cell506.linearCheck = true ∨ cell506.check = true :=
  Or.inl (by decide +kernel)

def cell507 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 30, 30], ![6, 66, 90, 366, 366], 6544985/10^8, 198727195/10^8⟩
theorem cell507_ok : cell507.linearCheck = true ∨ cell507.check = true :=
  Or.inl (by decide +kernel)

def cell508 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 30, 31], ![6, 66, 90, 366, 378], 6544985/10^8, 209052846/10^8⟩
theorem cell508_ok : cell508.linearCheck = true ∨ cell508.check = true :=
  Or.inl (by decide +kernel)

def cell509 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 30, 32], ![6, 66, 90, 366, 390], 6544985/10^8, 220557474/10^8⟩
theorem cell509_ok : cell509.linearCheck = true ∨ cell509.check = true :=
  Or.inr (by decide +kernel)

def cell510 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 31, 31], ![6, 66, 90, 378, 378], 6544985/10^8, 219672238/10^8⟩
theorem cell510_ok : cell510.linearCheck = true ∨ cell510.check = true :=
  Or.inr (by decide +kernel)

def cell511 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 32, 35], ![6, 66, 90, 390, 426], 6544985/10^8, 281798314/10^8⟩
theorem cell511_ok : cell511.linearCheck = true ∨ cell511.check = true :=
  Or.inl (by decide +kernel)

def cell512 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 33, 34], ![6, 66, 90, 402, 414], 6544985/10^8, 281337450/10^8⟩
theorem cell512_ok : cell512.linearCheck = true ∨ cell512.check = true :=
  Or.inl (by decide +kernel)

def cell513 : QuadraticCell :=
  ⟨48, ![0, 5, 7, 33, 35], ![6, 66, 90, 402, 426], 6544985/10^8, 294418061/10^8⟩
theorem cell513_ok : cell513.linearCheck = true ∨ cell513.check = true :=
  Or.inl (by decide +kernel)

def cell514 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 20, 20], ![6, 66, 102, 246, 246], 6544985/10^8, 286986312/10^8⟩
theorem cell514_ok : cell514.linearCheck = true ∨ cell514.check = true :=
  Or.inl (by decide +kernel)

def cell515 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 20, 21], ![6, 66, 102, 246, 258], 6544985/10^8, 273998093/10^8⟩
theorem cell515_ok : cell515.linearCheck = true ∨ cell515.check = true :=
  Or.inr (by decide +kernel)

def cell516 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 23, 23], ![6, 66, 102, 282, 282], 6544985/10^8, 212180693/10^8⟩
theorem cell516_ok : cell516.linearCheck = true ∨ cell516.check = true :=
  Or.inl (by decide +kernel)

def cell517 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 30, 32], ![6, 66, 102, 366, 390], 6544985/10^8, 209052846/10^8⟩
theorem cell517_ok : cell517.linearCheck = true ∨ cell517.check = true :=
  Or.inl (by decide +kernel)

def cell518 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 31, 32], ![6, 66, 102, 378, 390], 6544985/10^8, 219672238/10^8⟩
theorem cell518_ok : cell518.linearCheck = true ∨ cell518.check = true :=
  Or.inr (by decide +kernel)

def cell519 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 33, 35], ![6, 66, 102, 402, 426], 6544985/10^8, 282369875/10^8⟩
theorem cell519_ok : cell519.linearCheck = true ∨ cell519.check = true :=
  Or.inl (by decide +kernel)

def cell520 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 34, 34], ![6, 66, 102, 414, 414], 6544985/10^8, 282235478/10^8⟩
theorem cell520_ok : cell520.linearCheck = true ∨ cell520.check = true :=
  Or.inl (by decide +kernel)

def cell521 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 34, 35], ![6, 66, 102, 414, 426], 6544985/10^8, 295315458/10^8⟩
theorem cell521_ok : cell521.linearCheck = true ∨ cell521.check = true :=
  Or.inl (by decide +kernel)

def cell522 : QuadraticCell :=
  ⟨48, ![0, 5, 8, 35, 35], ![6, 66, 102, 426, 426], 6544985/10^8, 308395494/10^8⟩
theorem cell522_ok : cell522.linearCheck = true ∨ cell522.check = true :=
  Or.inl (by decide +kernel)

def cell523 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 20, 20], ![6, 66, 114, 246, 246], 6544985/10^8, 285765276/10^8⟩
theorem cell523_ok : cell523.linearCheck = true ∨ cell523.check = true :=
  Or.inl (by decide +kernel)

def cell524 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 20, 21], ![6, 66, 114, 246, 258], 6544985/10^8, 272718911/10^8⟩
theorem cell524_ok : cell524.linearCheck = true ∨ cell524.check = true :=
  Or.inr (by decide +kernel)

def cell525 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 23, 23], ![6, 66, 114, 282, 282], 6544985/10^8, 209892410/10^8⟩
theorem cell525_ok : cell525.linearCheck = true ∨ cell525.check = true :=
  Or.inl (by decide +kernel)

def cell526 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 30, 32], ![6, 66, 114, 366, 390], 6544985/10^8, 196963760/10^8⟩
theorem cell526_ok : cell526.linearCheck = true ∨ cell526.check = true :=
  Or.inl (by decide +kernel)

def cell527 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 30, 33], ![6, 66, 114, 366, 402], 6544985/10^8, 209052846/10^8⟩
theorem cell527_ok : cell527.linearCheck = true ∨ cell527.check = true :=
  Or.inl (by decide +kernel)

def cell528 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 31, 32], ![6, 66, 114, 378, 390], 6544985/10^8, 207405345/10^8⟩
theorem cell528_ok : cell528.linearCheck = true ∨ cell528.check = true :=
  Or.inl (by decide +kernel)

def cell529 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 32, 32], ![6, 66, 114, 390, 390], 6544985/10^8, 218996540/10^8⟩
theorem cell529_ok : cell529.linearCheck = true ∨ cell529.check = true :=
  Or.inr (by decide +kernel)

def cell530 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 34, 35], ![6, 66, 114, 414, 426], 6544985/10^8, 282735769/10^8⟩
theorem cell530_ok : cell530.linearCheck = true ∨ cell530.check = true :=
  Or.inl (by decide +kernel)

def cell531 : QuadraticCell :=
  ⟨48, ![0, 5, 9, 35, 35], ![6, 66, 114, 426, 426], 6544985/10^8, 295813338/10^8⟩
theorem cell531_ok : cell531.linearCheck = true ∨ cell531.check = true :=
  Or.inl (by decide +kernel)

def cell532 : QuadraticCell :=
  ⟨48, ![0, 5, 12, 16, 37], ![6, 66, 150, 198, 450], 6544985/10^8, 280630856/10^8⟩
theorem cell532_ok : cell532.linearCheck = true ∨ cell532.check = true :=
  Or.inl (by decide +kernel)

def cell533 : QuadraticCell :=
  ⟨48, ![0, 5, 12, 16, 38], ![6, 66, 150, 198, 462], 6544985/10^8, 293022702/10^8⟩
theorem cell533_ok : cell533.linearCheck = true ∨ cell533.check = true :=
  Or.inl (by decide +kernel)

def cell534 : QuadraticCell :=
  ⟨48, ![0, 5, 12, 16, 39], ![6, 66, 150, 198, 474], 6544985/10^8, 305882999/10^8⟩
theorem cell534_ok : cell534.linearCheck = true ∨ cell534.check = true :=
  Or.inl (by decide +kernel)

def cell535 : QuadraticCell :=
  ⟨48, ![0, 5, 12, 17, 38], ![6, 66, 150, 210, 462], 6544985/10^8, 279979507/10^8⟩
theorem cell535_ok : cell535.linearCheck = true ∨ cell535.check = true :=
  Or.inl (by decide +kernel)

def cell536 : QuadraticCell :=
  ⟨48, ![0, 5, 12, 17, 39], ![6, 66, 150, 210, 474], 6544985/10^8, 292848227/10^8⟩
theorem cell536_ok : cell536.linearCheck = true ∨ cell536.check = true :=
  Or.inl (by decide +kernel)

def cell537 : QuadraticCell :=
  ⟨48, ![0, 5, 13, 16, 38], ![6, 66, 162, 198, 462], 6544985/10^8, 281299679/10^8⟩
theorem cell537_ok : cell537.linearCheck = true ∨ cell537.check = true :=
  Or.inl (by decide +kernel)

def cell538 : QuadraticCell :=
  ⟨48, ![0, 5, 13, 16, 39], ![6, 66, 162, 198, 474], 6544985/10^8, 294110641/10^8⟩
theorem cell538_ok : cell538.linearCheck = true ∨ cell538.check = true :=
  Or.inl (by decide +kernel)

def cell539 : QuadraticCell :=
  ⟨48, ![0, 5, 13, 17, 39], ![6, 66, 162, 210, 474], 6544985/10^8, 281057117/10^8⟩
theorem cell539_ok : cell539.linearCheck = true ∨ cell539.check = true :=
  Or.inl (by decide +kernel)

def cell540 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 14, 37], ![6, 66, 174, 174, 450], 6544985/10^8, 282511193/10^8⟩
theorem cell540_ok : cell540.linearCheck = true ∨ cell540.check = true :=
  Or.inl (by decide +kernel)

def cell541 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 14, 38], ![6, 66, 174, 174, 462], 6544985/10^8, 294804240/10^8⟩
theorem cell541_ok : cell541.linearCheck = true ∨ cell541.check = true :=
  Or.inl (by decide +kernel)

def cell542 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 14, 39], ![6, 66, 174, 174, 474], 6544985/10^8, 307609014/10^8⟩
theorem cell542_ok : cell542.linearCheck = true ∨ cell542.check = true :=
  Or.inl (by decide +kernel)

def cell543 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 15, 38], ![6, 66, 174, 186, 462], 6544985/10^8, 282024787/10^8⟩
theorem cell543_ok : cell543.linearCheck = true ∨ cell543.check = true :=
  Or.inl (by decide +kernel)

def cell544 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 15, 39], ![6, 66, 174, 186, 474], 6544985/10^8, 294804240/10^8⟩
theorem cell544_ok : cell544.linearCheck = true ∨ cell544.check = true :=
  Or.inl (by decide +kernel)

def cell545 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 16, 39], ![6, 66, 174, 198, 474], 6544985/10^8, 281766646/10^8⟩
theorem cell545_ok : cell545.linearCheck = true ∨ cell545.check = true :=
  Or.inl (by decide +kernel)

def cell546 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 16, 40], ![6, 66, 174, 198, 486], 6544985/10^8, 294804240/10^8⟩
theorem cell546_ok : cell546.linearCheck = true ∨ cell546.check = true :=
  Or.inl (by decide +kernel)

def cell547 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 16, 41], ![6, 66, 174, 198, 498], 6544985/10^8, 307868207/10^8⟩
theorem cell547_ok : cell547.linearCheck = true ∨ cell547.check = true :=
  Or.inl (by decide +kernel)

def cell548 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 17, 34], ![6, 66, 174, 210, 414], 6544985/10^8, 213504087/10^8⟩
theorem cell548_ok : cell548.linearCheck = true ∨ cell548.check = true :=
  Or.inr (by decide +kernel)

def cell549 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 17, 40], ![6, 66, 174, 210, 486], 6544985/10^8, 281741819/10^8⟩
theorem cell549_ok : cell549.linearCheck = true ∨ cell549.check = true :=
  Or.inl (by decide +kernel)

def cell550 : QuadraticCell :=
  ⟨48, ![0, 5, 14, 17, 41], ![6, 66, 174, 210, 498], 6544985/10^8, 294804240/10^8⟩
theorem cell550_ok : cell550.linearCheck = true ∨ cell550.check = true :=
  Or.inl (by decide +kernel)

def cell551 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 15, 39], ![6, 66, 186, 186, 474], 6544985/10^8, 282024787/10^8⟩
theorem cell551_ok : cell551.linearCheck = true ∨ cell551.check = true :=
  Or.inl (by decide +kernel)

def cell552 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 16, 34], ![6, 66, 186, 198, 414], 6544985/10^8, 214269784/10^8⟩
theorem cell552_ok : cell552.linearCheck = true ∨ cell552.check = true :=
  Or.inr (by decide +kernel)

def cell553 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 16, 40], ![6, 66, 186, 198, 486], 6544985/10^8, 282024787/10^8⟩
theorem cell553_ok : cell553.linearCheck = true ∨ cell553.check = true :=
  Or.inl (by decide +kernel)

def cell554 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 16, 41], ![6, 66, 186, 198, 498], 6544985/10^8, 295094439/10^8⟩
theorem cell554_ok : cell554.linearCheck = true ∨ cell554.check = true :=
  Or.inl (by decide +kernel)

def cell555 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 17, 34], ![6, 66, 186, 210, 414], 6544985/10^8, 201263018/10^8⟩
theorem cell555_ok : cell555.linearCheck = true ∨ cell555.check = true :=
  Or.inl (by decide +kernel)

def cell556 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 17, 35], ![6, 66, 186, 210, 426], 6544985/10^8, 209692599/10^8⟩
theorem cell556_ok : cell556.linearCheck = true ∨ cell556.check = true :=
  Or.inl (by decide +kernel)

def cell557 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 17, 36], ![6, 66, 186, 210, 438], 6544985/10^8, 219732857/10^8⟩
theorem cell557_ok : cell557.linearCheck = true ∨ cell557.check = true :=
  Or.inr (by decide +kernel)

def cell558 : QuadraticCell :=
  ⟨48, ![0, 5, 15, 17, 41], ![6, 66, 186, 210, 498], 6544985/10^8, 282024787/10^8⟩
theorem cell558_ok : cell558.linearCheck = true ∨ cell558.check = true :=
  Or.inl (by decide +kernel)

def cell559 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 16, 34], ![6, 66, 198, 198, 414], 6544985/10^8, 201568239/10^8⟩
theorem cell559_ok : cell559.linearCheck = true ∨ cell559.check = true :=
  Or.inl (by decide +kernel)

def cell560 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 16, 35], ![6, 66, 198, 198, 426], 6544985/10^8, 209915280/10^8⟩
theorem cell560_ok : cell560.linearCheck = true ∨ cell560.check = true :=
  Or.inl (by decide +kernel)

def cell561 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 16, 36], ![6, 66, 198, 198, 438], 6544985/10^8, 219888831/10^8⟩
theorem cell561_ok : cell561.linearCheck = true ∨ cell561.check = true :=
  Or.inr (by decide +kernel)

def cell562 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 16, 41], ![6, 66, 198, 198, 498], 6544985/10^8, 282070259/10^8⟩
theorem cell562_ok : cell562.linearCheck = true ∨ cell562.check = true :=
  Or.inl (by decide +kernel)

def cell563 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 17, 34], ![6, 66, 198, 210, 414], 6544985/10^8, 188584981/10^8⟩
theorem cell563_ok : cell563.linearCheck = true ∨ cell563.check = true :=
  Or.inl (by decide +kernel)

def cell564 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 17, 35], ![6, 66, 198, 210, 426], 6544985/10^8, 196867948/10^8⟩
theorem cell564_ok : cell564.linearCheck = true ∨ cell564.check = true :=
  Or.inl (by decide +kernel)

def cell565 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 17, 36], ![6, 66, 198, 210, 438], 6544985/10^8, 206814343/10^8⟩
theorem cell565_ok : cell565.linearCheck = true ∨ cell565.check = true :=
  Or.inl (by decide +kernel)

def cell566 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 17, 37], ![6, 66, 198, 210, 450], 6544985/10^8, 218039319/10^8⟩
theorem cell566_ok : cell566.linearCheck = true ∨ cell566.check = true :=
  Or.inr (by decide +kernel)

def cell567 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 18, 38], ![6, 66, 198, 222, 462], 6544985/10^8, 217259520/10^8⟩
theorem cell567_ok : cell567.linearCheck = true ∨ cell567.check = true :=
  Or.inr (by decide +kernel)

def cell568 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 19, 38], ![6, 66, 198, 234, 462], 6544985/10^8, 204770188/10^8⟩
theorem cell568_ok : cell568.linearCheck = true ∨ cell568.check = true :=
  Or.inl (by decide +kernel)

def cell569 : QuadraticCell :=
  ⟨48, ![0, 5, 16, 19, 39], ![6, 66, 198, 234, 474], 6544985/10^8, 217574281/10^8⟩
theorem cell569_ok : cell569.linearCheck = true ∨ cell569.check = true :=
  Or.inr (by decide +kernel)

def cell570 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 17, 34], ![6, 66, 210, 210, 414], 6544985/10^8, 175616174/10^8⟩
theorem cell570_ok : cell570.linearCheck = true ∨ cell570.check = true :=
  Or.inl (by decide +kernel)

def cell571 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 17, 35], ![6, 66, 210, 210, 426], 6544985/10^8, 183825348/10^8⟩
theorem cell571_ok : cell571.linearCheck = true ∨ cell571.check = true :=
  Or.inl (by decide +kernel)

def cell572 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 17, 36], ![6, 66, 210, 210, 438], 6544985/10^8, 193740683/10^8⟩
theorem cell572_ok : cell572.linearCheck = true ∨ cell572.check = true :=
  Or.inl (by decide +kernel)

def cell573 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 17, 37], ![6, 66, 210, 210, 450], 6544985/10^8, 204958693/10^8⟩
theorem cell573_ok : cell573.linearCheck = true ∨ cell573.check = true :=
  Or.inl (by decide +kernel)

def cell574 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 17, 38], ![6, 66, 210, 210, 462], 6544985/10^8, 217101525/10^8⟩
theorem cell574_ok : cell574.linearCheck = true ∨ cell574.check = true :=
  Or.inr (by decide +kernel)

def cell575 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 18, 38], ![6, 66, 210, 222, 462], 6544985/10^8, 204185556/10^8⟩
theorem cell575_ok : cell575.linearCheck = true ∨ cell575.check = true :=
  Or.inl (by decide +kernel)

def cell576 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 18, 39], ![6, 66, 210, 222, 474], 6544985/10^8, 216945368/10^8⟩
theorem cell576_ok : cell576.linearCheck = true ∨ cell576.check = true :=
  Or.inr (by decide +kernel)

def cell577 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 19, 38], ![6, 66, 210, 234, 462], 6544985/10^8, 191706592/10^8⟩
theorem cell577_ok : cell577.linearCheck = true ∨ cell577.check = true :=
  Or.inl (by decide +kernel)

def cell578 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 19, 39], ![6, 66, 210, 234, 474], 6544985/10^8, 204520440/10^8⟩
theorem cell578_ok : cell578.linearCheck = true ∨ cell578.check = true :=
  Or.inl (by decide +kernel)

def cell579 : QuadraticCell :=
  ⟨48, ![0, 5, 17, 19, 40], ![6, 66, 210, 234, 486], 6544985/10^8, 217575197/10^8⟩
theorem cell579_ok : cell579.linearCheck = true ∨ cell579.check = true :=
  Or.inr (by decide +kernel)

def cell580 : QuadraticCell :=
  ⟨48, ![0, 5, 19, 21, 44], ![6, 66, 234, 258, 534], 6544985/10^8, 219873514/10^8⟩
theorem cell580_ok : cell580.linearCheck = true ∨ cell580.check = true :=
  Or.inr (by decide +kernel)

def cell581 : QuadraticCell :=
  ⟨48, ![0, 5, 30, 32, 46], ![6, 66, 366, 390, 558], 6544985/10^8, 285711942/10^8⟩
theorem cell581_ok : cell581.linearCheck = true ∨ cell581.check = true :=
  Or.inl (by decide +kernel)

def cell582 : QuadraticCell :=
  ⟨48, ![0, 5, 30, 32, 47], ![6, 66, 366, 390, 570], 6544985/10^8, 282484616/10^8⟩
theorem cell582_ok : cell582.linearCheck = true ∨ cell582.check = true :=
  Or.inl (by decide +kernel)

def cell583 : QuadraticCell :=
  ⟨48, ![0, 5, 30, 33, 46], ![6, 66, 366, 402, 558], 6544985/10^8, 298791973/10^8⟩
theorem cell583_ok : cell583.linearCheck = true ∨ cell583.check = true :=
  Or.inl (by decide +kernel)

def cell584 : QuadraticCell :=
  ⟨48, ![0, 5, 30, 33, 47], ![6, 66, 366, 402, 570], 6544985/10^8, 295557639/10^8⟩
theorem cell584_ok : cell584.linearCheck = true ∨ cell584.check = true :=
  Or.inl (by decide +kernel)

def cell585 : QuadraticCell :=
  ⟨48, ![0, 5, 31, 32, 46], ![6, 66, 378, 390, 558], 6544985/10^8, 298397094/10^8⟩
theorem cell585_ok : cell585.linearCheck = true ∨ cell585.check = true :=
  Or.inl (by decide +kernel)

def cell586 : QuadraticCell :=
  ⟨48, ![0, 5, 31, 32, 47], ![6, 66, 378, 390, 570], 6544985/10^8, 295018588/10^8⟩
theorem cell586_ok : cell586.linearCheck = true ∨ cell586.check = true :=
  Or.inl (by decide +kernel)

def cell587 : QuadraticCell :=
  ⟨48, ![0, 5, 31, 33, 46], ![6, 66, 378, 402, 558], 6544985/10^8, 311475040/10^8⟩
theorem cell587_ok : cell587.linearCheck = true ∨ cell587.check = true :=
  Or.inl (by decide +kernel)

def cell588 : QuadraticCell :=
  ⟨48, ![0, 5, 31, 33, 47], ![6, 66, 378, 402, 570], 6544985/10^8, 308096206/10^8⟩
theorem cell588_ok : cell588.linearCheck = true ∨ cell588.check = true :=
  Or.inl (by decide +kernel)

def cell589 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 18, 22], ![6, 78, 78, 222, 270], 6544985/10^8, 289521394/10^8⟩
theorem cell589_ok : cell589.linearCheck = true ∨ cell589.check = true :=
  Or.inl (by decide +kernel)

def cell590 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 18, 23], ![6, 78, 78, 222, 282], 6544985/10^8, 277789283/10^8⟩
theorem cell590_ok : cell590.linearCheck = true ∨ cell590.check = true :=
  Or.inl (by decide +kernel)

def cell591 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 19, 22], ![6, 78, 78, 234, 270], 6544985/10^8, 276479917/10^8⟩
theorem cell591_ok : cell591.linearCheck = true ∨ cell591.check = true :=
  Or.inr (by decide +kernel)

def cell592 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 20, 20], ![6, 78, 78, 246, 246], 6544985/10^8, 288779905/10^8⟩
theorem cell592_ok : cell592.linearCheck = true ∨ cell592.check = true :=
  Or.inl (by decide +kernel)

def cell593 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 20, 21], ![6, 78, 78, 246, 258], 6544985/10^8, 275880273/10^8⟩
theorem cell593_ok : cell593.linearCheck = true ∨ cell593.check = true :=
  Or.inr (by decide +kernel)

def cell594 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 21, 25], ![6, 78, 78, 258, 306], 6544985/10^8, 219165518/10^8⟩
theorem cell594_ok : cell594.linearCheck = true ∨ cell594.check = true :=
  Or.inr (by decide +kernel)

def cell595 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 22, 24], ![6, 78, 78, 270, 294], 6544985/10^8, 216236277/10^8⟩
theorem cell595_ok : cell595.linearCheck = true ∨ cell595.check = true :=
  Or.inr (by decide +kernel)

def cell596 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 22, 25], ![6, 78, 78, 270, 306], 6544985/10^8, 207315979/10^8⟩
theorem cell596_ok : cell596.linearCheck = true ∨ cell596.check = true :=
  Or.inl (by decide +kernel)

def cell597 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 23, 23], ![6, 78, 78, 282, 282], 6544985/10^8, 215272426/10^8⟩
theorem cell597_ok : cell597.linearCheck = true ∨ cell597.check = true :=
  Or.inr (by decide +kernel)

def cell598 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 23, 24], ![6, 78, 78, 282, 294], 6544985/10^8, 205100458/10^8⟩
theorem cell598_ok : cell598.linearCheck = true ∨ cell598.check = true :=
  Or.inl (by decide +kernel)

def cell599 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 23, 25], ![6, 78, 78, 282, 306], 6544985/10^8, 196515980/10^8⟩
theorem cell599_ok : cell599.linearCheck = true ∨ cell599.check = true :=
  Or.inl (by decide +kernel)

def cell600 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 30, 30], ![6, 78, 78, 366, 366], 6544985/10^8, 199892918/10^8⟩
theorem cell600_ok : cell600.linearCheck = true ∨ cell600.check = true :=
  Or.inl (by decide +kernel)

def cell601 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 30, 31], ![6, 78, 78, 366, 378], 6544985/10^8, 210168267/10^8⟩
theorem cell601_ok : cell601.linearCheck = true ∨ cell601.check = true :=
  Or.inl (by decide +kernel)

def cell602 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 32, 35], ![6, 78, 78, 390, 426], 6544985/10^8, 282767301/10^8⟩
theorem cell602_ok : cell602.linearCheck = true ∨ cell602.check = true :=
  Or.inl (by decide +kernel)

def cell603 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 33, 34], ![6, 78, 78, 402, 414], 6544985/10^8, 282289457/10^8⟩
theorem cell603_ok : cell603.linearCheck = true ∨ cell603.check = true :=
  Or.inl (by decide +kernel)

def cell604 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 33, 35], ![6, 78, 78, 402, 426], 6544985/10^8, 295370005/10^8⟩
theorem cell604_ok : cell604.linearCheck = true ∨ cell604.check = true :=
  Or.inl (by decide +kernel)

def cell605 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 34, 34], ![6, 78, 78, 414, 414], 6544985/10^8, 295257305/10^8⟩
theorem cell605_ok : cell605.linearCheck = true ∨ cell605.check = true :=
  Or.inl (by decide +kernel)

def cell606 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 34, 35], ![6, 78, 78, 414, 426], 6544985/10^8, 308337894/10^8⟩
theorem cell606_ok : cell606.linearCheck = true ∨ cell606.check = true :=
  Or.inl (by decide +kernel)

def cell607 : QuadraticCell :=
  ⟨48, ![0, 6, 6, 35, 35], ![6, 78, 78, 426, 426], 6544985/10^8, 321418485/10^8⟩
theorem cell607_ok : cell607.linearCheck = true ∨ cell607.check = true :=
  Or.inl (by decide +kernel)

def cell608 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 18, 22], ![6, 78, 90, 222, 270], 6544985/10^8, 290802288/10^8⟩
theorem cell608_ok : cell608.linearCheck = true ∨ cell608.check = true :=
  Or.inl (by decide +kernel)

def cell609 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 18, 23], ![6, 78, 90, 222, 282], 6544985/10^8, 278817352/10^8⟩
theorem cell609_ok : cell609.linearCheck = true ∨ cell609.check = true :=
  Or.inl (by decide +kernel)

def cell610 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 19, 22], ![6, 78, 90, 234, 270], 6544985/10^8, 277820946/10^8⟩
theorem cell610_ok : cell610.linearCheck = true ∨ cell610.check = true :=
  Or.inl (by decide +kernel)

def cell611 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 20, 20], ![6, 78, 90, 246, 246], 6544985/10^8, 290365332/10^8⟩
theorem cell611_ok : cell611.linearCheck = true ∨ cell611.check = true :=
  Or.inl (by decide +kernel)

def cell612 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 20, 21], ![6, 78, 90, 246, 258], 6544985/10^8, 277379790/10^8⟩
theorem cell612_ok : cell612.linearCheck = true ∨ cell612.check = true :=
  Or.inr (by decide +kernel)

def cell613 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 21, 25], ![6, 78, 90, 258, 306], 6544985/10^8, 219139730/10^8⟩
theorem cell613_ok : cell613.linearCheck = true ∨ cell613.check = true :=
  Or.inr (by decide +kernel)

def cell614 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 22, 24], ![6, 78, 90, 270, 294], 6544985/10^8, 216466728/10^8⟩
theorem cell614_ok : cell614.linearCheck = true ∨ cell614.check = true :=
  Or.inr (by decide +kernel)

def cell615 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 22, 25], ![6, 78, 90, 270, 306], 6544985/10^8, 206972596/10^8⟩
theorem cell615_ok : cell615.linearCheck = true ∨ cell615.check = true :=
  Or.inl (by decide +kernel)

def cell616 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 23, 23], ![6, 78, 90, 282, 282], 6544985/10^8, 215590243/10^8⟩
theorem cell616_ok : cell616.linearCheck = true ∨ cell616.check = true :=
  Or.inr (by decide +kernel)

def cell617 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 23, 24], ![6, 78, 90, 282, 294], 6544985/10^8, 204926356/10^8⟩
theorem cell617_ok : cell617.linearCheck = true ∨ cell617.check = true :=
  Or.inl (by decide +kernel)

def cell618 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 23, 25], ![6, 78, 90, 282, 306], 6544985/10^8, 195717062/10^8⟩
theorem cell618_ok : cell618.linearCheck = true ∨ cell618.check = true :=
  Or.inl (by decide +kernel)

def cell619 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 30, 30], ![6, 78, 90, 366, 366], 6544985/10^8, 189962792/10^8⟩
theorem cell619_ok : cell619.linearCheck = true ∨ cell619.check = true :=
  Or.inl (by decide +kernel)

def cell620 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 30, 31], ![6, 78, 90, 366, 378], 6544985/10^8, 199892918/10^8⟩
theorem cell620_ok : cell620.linearCheck = true ∨ cell620.check = true :=
  Or.inl (by decide +kernel)

def cell621 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 30, 32], ![6, 78, 90, 366, 390], 6544985/10^8, 211114047/10^8⟩
theorem cell621_ok : cell621.linearCheck = true ∨ cell621.check = true :=
  Or.inl (by decide +kernel)

def cell622 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 31, 31], ![6, 78, 90, 378, 378], 6544985/10^8, 210168267/10^8⟩
theorem cell622_ok : cell622.linearCheck = true ∨ cell622.check = true :=
  Or.inl (by decide +kernel)

def cell623 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 33, 35], ![6, 78, 90, 402, 426], 6544985/10^8, 284140020/10^8⟩
theorem cell623_ok : cell623.linearCheck = true ∨ cell623.check = true :=
  Or.inl (by decide +kernel)

def cell624 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 34, 34], ![6, 78, 90, 414, 414], 6544985/10^8, 283988009/10^8⟩
theorem cell624_ok : cell624.linearCheck = true ∨ cell624.check = true :=
  Or.inl (by decide +kernel)

def cell625 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 34, 35], ![6, 78, 90, 414, 426], 6544985/10^8, 297066004/10^8⟩
theorem cell625_ok : cell625.linearCheck = true ∨ cell625.check = true :=
  Or.inl (by decide +kernel)

def cell626 : QuadraticCell :=
  ⟨48, ![0, 6, 7, 35, 35], ![6, 78, 90, 426, 426], 6544985/10^8, 310144222/10^8⟩
theorem cell626_ok : cell626.linearCheck = true ∨ cell626.check = true :=
  Or.inl (by decide +kernel)

def cell627 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 20, 20], ![6, 78, 102, 246, 246], 6544985/10^8, 290829561/10^8⟩
theorem cell627_ok : cell627.linearCheck = true ∨ cell627.check = true :=
  Or.inl (by decide +kernel)

def cell628 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 20, 21], ![6, 78, 102, 246, 258], 6544985/10^8, 277785329/10^8⟩
theorem cell628_ok : cell628.linearCheck = true ∨ cell628.check = true :=
  Or.inl (by decide +kernel)

def cell629 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 22, 24], ![6, 78, 102, 270, 294], 6544985/10^8, 215775625/10^8⟩
theorem cell629_ok : cell629.linearCheck = true ∨ cell629.check = true :=
  Or.inr (by decide +kernel)

def cell630 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 22, 25], ![6, 78, 102, 270, 306], 6544985/10^8, 205744041/10^8⟩
theorem cell630_ok : cell630.linearCheck = true ∨ cell630.check = true :=
  Or.inl (by decide +kernel)

def cell631 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 23, 23], ![6, 78, 102, 282, 282], 6544985/10^8, 214989710/10^8⟩
theorem cell631_ok : cell631.linearCheck = true ∨ cell631.check = true :=
  Or.inr (by decide +kernel)

def cell632 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 23, 24], ![6, 78, 102, 282, 294], 6544985/10^8, 203875284/10^8⟩
theorem cell632_ok : cell632.linearCheck = true ∨ cell632.check = true :=
  Or.inl (by decide +kernel)

def cell633 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 23, 25], ![6, 78, 102, 282, 306], 6544985/10^8, 194080310/10^8⟩
theorem cell633_ok : cell633.linearCheck = true ∨ cell633.check = true :=
  Or.inl (by decide +kernel)

def cell634 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 30, 32], ![6, 78, 102, 366, 390], 6544985/10^8, 199892918/10^8⟩
theorem cell634_ok : cell634.linearCheck = true ∨ cell634.check = true :=
  Or.inl (by decide +kernel)

def cell635 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 30, 33], ![6, 78, 102, 366, 402], 6544985/10^8, 211876372/10^8⟩
theorem cell635_ok : cell635.linearCheck = true ∨ cell635.check = true :=
  Or.inl (by decide +kernel)

def cell636 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 31, 32], ![6, 78, 102, 378, 390], 6544985/10^8, 210168267/10^8⟩
theorem cell636_ok : cell636.linearCheck = true ∨ cell636.check = true :=
  Or.inl (by decide +kernel)

def cell637 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 34, 35], ![6, 78, 102, 414, 426], 6544985/10^8, 285129729/10^8⟩
theorem cell637_ok : cell637.linearCheck = true ∨ cell637.check = true :=
  Or.inl (by decide +kernel)

def cell638 : QuadraticCell :=
  ⟨48, ![0, 6, 8, 35, 35], ![6, 78, 102, 426, 426], 6544985/10^8, 298201330/10^8⟩
theorem cell638_ok : cell638.linearCheck = true ∨ cell638.check = true :=
  Or.inl (by decide +kernel)

def cell639 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 20, 20], ![6, 78, 114, 246, 246], 6544985/10^8, 290170019/10^8⟩
theorem cell639_ok : cell639.linearCheck = true ∨ cell639.check = true :=
  Or.inl (by decide +kernel)

def cell640 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 20, 21], ![6, 78, 114, 246, 258], 6544985/10^8, 277094741/10^8⟩
theorem cell640_ok : cell640.linearCheck = true ∨ cell640.check = true :=
  Or.inr (by decide +kernel)

def cell641 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 22, 24], ![6, 78, 114, 270, 294], 6544985/10^8, 214165981/10^8⟩
theorem cell641_ok : cell641.linearCheck = true ∨ cell641.check = true :=
  Or.inr (by decide +kernel)

def cell642 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 22, 25], ![6, 78, 114, 270, 306], 6544985/10^8, 203635592/10^8⟩
theorem cell642_ok : cell642.linearCheck = true ∨ cell642.check = true :=
  Or.inl (by decide +kernel)

def cell643 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 23, 23], ![6, 78, 114, 282, 282], 6544985/10^8, 213473439/10^8⟩
theorem cell643_ok : cell643.linearCheck = true ∨ cell643.check = true :=
  Or.inr (by decide +kernel)

def cell644 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 23, 24], ![6, 78, 114, 282, 294], 6544985/10^8, 201951749/10^8⟩
theorem cell644_ok : cell644.linearCheck = true ∨ cell644.check = true :=
  Or.inl (by decide +kernel)

def cell645 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 23, 25], ![6, 78, 114, 282, 306], 6544985/10^8, 191612738/10^8⟩
theorem cell645_ok : cell645.linearCheck = true ∨ cell645.check = true :=
  Or.inl (by decide +kernel)

def cell646 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 30, 32], ![6, 78, 114, 366, 390], 6544985/10^8, 188055751/10^8⟩
theorem cell646_ok : cell646.linearCheck = true ∨ cell646.check = true :=
  Or.inl (by decide +kernel)

def cell647 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 30, 33], ![6, 78, 114, 366, 402], 6544985/10^8, 199892918/10^8⟩
theorem cell647_ok : cell647.linearCheck = true ∨ cell647.check = true :=
  Or.inl (by decide +kernel)

def cell648 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 30, 34], ![6, 78, 114, 366, 414], 6544985/10^8, 212444233/10^8⟩
theorem cell648_ok : cell648.linearCheck = true ∨ cell648.check = true :=
  Or.inr (by decide +kernel)

def cell649 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 31, 32], ![6, 78, 114, 378, 390], 6544985/10^8, 198110934/10^8⟩
theorem cell649_ok : cell649.linearCheck = true ∨ cell649.check = true :=
  Or.inl (by decide +kernel)

def cell650 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 31, 33], ![6, 78, 114, 378, 402], 6544985/10^8, 210168267/10^8⟩
theorem cell650_ok : cell650.linearCheck = true ∨ cell650.check = true :=
  Or.inl (by decide +kernel)

def cell651 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 32, 32], ![6, 78, 114, 390, 390], 6544985/10^8, 209427564/10^8⟩
theorem cell651_ok : cell651.linearCheck = true ∨ cell651.check = true :=
  Or.inl (by decide +kernel)

def cell652 : QuadraticCell :=
  ⟨48, ![0, 6, 9, 35, 35], ![6, 78, 114, 426, 426], 6544985/10^8, 285723538/10^8⟩
theorem cell652_ok : cell652.linearCheck = true ∨ cell652.check = true :=
  Or.inl (by decide +kernel)

def cell653 : QuadraticCell :=
  ⟨48, ![0, 6, 12, 14, 24], ![6, 78, 150, 174, 294], 6544985/10^8, 298179001/10^8⟩
theorem cell653_ok : cell653.linearCheck = true ∨ cell653.check = true :=
  Or.inl (by decide +kernel)

def cell654 : QuadraticCell :=
  ⟨48, ![0, 6, 12, 14, 25], ![6, 78, 150, 174, 306], 6544985/10^8, 287266393/10^8⟩
theorem cell654_ok : cell654.linearCheck = true ∨ cell654.check = true :=
  Or.inl (by decide +kernel)

def cell655 : QuadraticCell :=
  ⟨48, ![0, 6, 12, 15, 24], ![6, 78, 150, 186, 294], 6544985/10^8, 288628611/10^8⟩
theorem cell655_ok : cell655.linearCheck = true ∨ cell655.check = true :=
  Or.inl (by decide +kernel)

def cell656 : QuadraticCell :=
  ⟨48, ![0, 6, 12, 15, 25], ![6, 78, 150, 186, 306], 6544985/10^8, 277500105/10^8⟩
theorem cell656_ok : cell656.linearCheck = true ∨ cell656.check = true :=
  Or.inr (by decide +kernel)

def cell657 : QuadraticCell :=
  ⟨48, ![0, 6, 12, 16, 37], ![6, 78, 150, 198, 450], 6544985/10^8, 278453590/10^8⟩
theorem cell657_ok : cell657.linearCheck = true ∨ cell657.check = true :=
  Or.inl (by decide +kernel)

def cell658 : QuadraticCell :=
  ⟨48, ![0, 6, 13, 14, 24], ![6, 78, 162, 174, 294], 6544985/10^8, 291308165/10^8⟩
theorem cell658_ok : cell658.linearCheck = true ∨ cell658.check = true :=
  Or.inl (by decide +kernel)

def cell659 : QuadraticCell :=
  ⟨48, ![0, 6, 13, 14, 25], ![6, 78, 162, 174, 306], 6544985/10^8, 280128025/10^8⟩
theorem cell659_ok : cell659.linearCheck = true ∨ cell659.check = true :=
  Or.inl (by decide +kernel)

def cell660 : QuadraticCell :=
  ⟨48, ![0, 6, 13, 15, 24], ![6, 78, 162, 186, 294], 6544985/10^8, 282111237/10^8⟩
theorem cell660_ok : cell660.linearCheck = true ∨ cell660.check = true :=
  Or.inl (by decide +kernel)

def cell661 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 14, 24], ![6, 78, 174, 174, 294], 6544985/10^8, 283424307/10^8⟩
theorem cell661_ok : cell661.linearCheck = true ∨ cell661.check = true :=
  Or.inl (by decide +kernel)

def cell662 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 14, 25], ![6, 78, 174, 174, 306], 6544985/10^8, 272002332/10^8⟩
theorem cell662_ok : cell662.linearCheck = true ∨ cell662.check = true :=
  Or.inr (by decide +kernel)

def cell663 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 14, 37], ![6, 78, 174, 174, 450], 6544985/10^8, 280633564/10^8⟩
theorem cell663_ok : cell663.linearCheck = true ∨ cell663.check = true :=
  Or.inl (by decide +kernel)

def cell664 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 14, 38], ![6, 78, 174, 174, 462], 6544985/10^8, 292713273/10^8⟩
theorem cell664_ok : cell664.linearCheck = true ∨ cell664.check = true :=
  Or.inl (by decide +kernel)

def cell665 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 14, 39], ![6, 78, 174, 174, 474], 6544985/10^8, 305391338/10^8⟩
theorem cell665_ok : cell665.linearCheck = true ∨ cell665.check = true :=
  Or.inl (by decide +kernel)

def cell666 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 15, 24], ![6, 78, 174, 186, 294], 6544985/10^8, 274581353/10^8⟩
theorem cell666_ok : cell666.linearCheck = true ∨ cell666.check = true :=
  Or.inr (by decide +kernel)

def cell667 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 15, 38], ![6, 78, 174, 186, 462], 6544985/10^8, 280072235/10^8⟩
theorem cell667_ok : cell667.linearCheck = true ∨ cell667.check = true :=
  Or.inl (by decide +kernel)

def cell668 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 15, 39], ![6, 78, 174, 186, 474], 6544985/10^8, 292713273/10^8⟩
theorem cell668_ok : cell668.linearCheck = true ∨ cell668.check = true :=
  Or.inl (by decide +kernel)

def cell669 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 16, 29], ![6, 78, 174, 198, 354], 6544985/10^8, 219243245/10^8⟩
theorem cell669_ok : cell669.linearCheck = true ∨ cell669.check = true :=
  Or.inr (by decide +kernel)

def cell670 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 16, 39], ![6, 78, 174, 198, 474], 6544985/10^8, 279736542/10^8⟩
theorem cell670_ok : cell670.linearCheck = true ∨ cell670.check = true :=
  Or.inl (by decide +kernel)

def cell671 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 16, 40], ![6, 78, 174, 198, 486], 6544985/10^8, 292713273/10^8⟩
theorem cell671_ok : cell671.linearCheck = true ∨ cell671.check = true :=
  Or.inl (by decide +kernel)

def cell672 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 16, 41], ![6, 78, 174, 198, 498], 6544985/10^8, 305793536/10^8⟩
theorem cell672_ok : cell672.linearCheck = true ∨ cell672.check = true :=
  Or.inl (by decide +kernel)

def cell673 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 17, 28], ![6, 78, 174, 210, 342], 6544985/10^8, 213477766/10^8⟩
theorem cell673_ok : cell673.linearCheck = true ∨ cell673.check = true :=
  Or.inr (by decide +kernel)

def cell674 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 17, 29], ![6, 78, 174, 210, 354], 6544985/10^8, 207414081/10^8⟩
theorem cell674_ok : cell674.linearCheck = true ∨ cell674.check = true :=
  Or.inl (by decide +kernel)

def cell675 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 17, 34], ![6, 78, 174, 210, 414], 6544985/10^8, 213336818/10^8⟩
theorem cell675_ok : cell675.linearCheck = true ∨ cell675.check = true :=
  Or.inr (by decide +kernel)

def cell676 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 17, 40], ![6, 78, 174, 210, 486], 6544985/10^8, 279633045/10^8⟩
theorem cell676_ok : cell676.linearCheck = true ∨ cell676.check = true :=
  Or.inl (by decide +kernel)

def cell677 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 17, 41], ![6, 78, 174, 210, 498], 6544985/10^8, 292713273/10^8⟩
theorem cell677_ok : cell677.linearCheck = true ∨ cell677.check = true :=
  Or.inl (by decide +kernel)

def cell678 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 18, 34], ![6, 78, 174, 222, 414], 6544985/10^8, 200258416/10^8⟩
theorem cell678_ok : cell678.linearCheck = true ∨ cell678.check = true :=
  Or.inl (by decide +kernel)

def cell679 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 18, 35], ![6, 78, 174, 222, 426], 6544985/10^8, 208288656/10^8⟩
theorem cell679_ok : cell679.linearCheck = true ∨ cell679.check = true :=
  Or.inl (by decide +kernel)

def cell680 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 18, 36], ![6, 78, 174, 222, 438], 6544985/10^8, 218008972/10^8⟩
theorem cell680_ok : cell680.linearCheck = true ∨ cell680.check = true :=
  Or.inr (by decide +kernel)

def cell681 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 18, 41], ![6, 78, 174, 222, 498], 6544985/10^8, 279763776/10^8⟩
theorem cell681_ok : cell681.linearCheck = true ∨ cell681.check = true :=
  Or.inl (by decide +kernel)

def cell682 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 19, 34], ![6, 78, 174, 234, 414], 6544985/10^8, 187265246/10^8⟩
theorem cell682_ok : cell682.linearCheck = true ∨ cell682.check = true :=
  Or.inl (by decide +kernel)

def cell683 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 19, 35], ![6, 78, 174, 234, 426], 6544985/10^8, 195391659/10^8⟩
theorem cell683_ok : cell683.linearCheck = true ∨ cell683.check = true :=
  Or.inl (by decide +kernel)

def cell684 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 19, 36], ![6, 78, 174, 234, 438], 6544985/10^8, 205215317/10^8⟩
theorem cell684_ok : cell684.linearCheck = true ∨ cell684.check = true :=
  Or.inl (by decide +kernel)

def cell685 : QuadraticCell :=
  ⟨48, ![0, 6, 14, 19, 37], ![6, 78, 174, 234, 450], 6544985/10^8, 216349747/10^8⟩
theorem cell685_ok : cell685.linearCheck = true ∨ cell685.check = true :=
  Or.inr (by decide +kernel)

def cell686 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 15, 39], ![6, 78, 186, 186, 474], 6544985/10^8, 280072235/10^8⟩
theorem cell686_ok : cell686.linearCheck = true ∨ cell686.check = true :=
  Or.inl (by decide +kernel)

def cell687 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 16, 28], ![6, 78, 186, 198, 342], 6544985/10^8, 215535124/10^8⟩
theorem cell687_ok : cell687.linearCheck = true ∨ cell687.check = true :=
  Or.inr (by decide +kernel)

def cell688 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 16, 29], ![6, 78, 186, 198, 354], 6544985/10^8, 209319529/10^8⟩
theorem cell688_ok : cell688.linearCheck = true ∨ cell688.check = true :=
  Or.inl (by decide +kernel)

def cell689 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 16, 34], ![6, 78, 186, 198, 414], 6544985/10^8, 214304532/10^8⟩
theorem cell689_ok : cell689.linearCheck = true ∨ cell689.check = true :=
  Or.inr (by decide +kernel)

def cell690 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 16, 40], ![6, 78, 186, 198, 486], 6544985/10^8, 280072235/10^8⟩
theorem cell690_ok : cell690.linearCheck = true ∨ cell690.check = true :=
  Or.inl (by decide +kernel)

def cell691 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 16, 41], ![6, 78, 186, 198, 498], 6544985/10^8, 293152755/10^8⟩
theorem cell691_ok : cell691.linearCheck = true ∨ cell691.check = true :=
  Or.inl (by decide +kernel)

def cell692 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 17, 28], ![6, 78, 186, 210, 342], 6544985/10^8, 204301091/10^8⟩
theorem cell692_ok : cell692.linearCheck = true ∨ cell692.check = true :=
  Or.inl (by decide +kernel)

def cell693 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 17, 29], ![6, 78, 186, 210, 354], 6544985/10^8, 197732676/10^8⟩
theorem cell693_ok : cell693.linearCheck = true ∨ cell693.check = true :=
  Or.inl (by decide +kernel)

def cell694 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 17, 34], ![6, 78, 186, 210, 414], 6544985/10^8, 201410927/10^8⟩
theorem cell694_ok : cell694.linearCheck = true ∨ cell694.check = true :=
  Or.inl (by decide +kernel)

def cell695 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 17, 35], ![6, 78, 186, 210, 426], 6544985/10^8, 209186652/10^8⟩
theorem cell695_ok : cell695.linearCheck = true ∨ cell695.check = true :=
  Or.inl (by decide +kernel)

def cell696 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 17, 36], ![6, 78, 186, 210, 438], 6544985/10^8, 218697558/10^8⟩
theorem cell696_ok : cell696.linearCheck = true ∨ cell696.check = true :=
  Or.inr (by decide +kernel)

def cell697 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 17, 41], ![6, 78, 186, 210, 498], 6544985/10^8, 280072235/10^8⟩
theorem cell697_ok : cell697.linearCheck = true ∨ cell697.check = true :=
  Or.inl (by decide +kernel)

def cell698 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 18, 34], ![6, 78, 186, 222, 414], 6544985/10^8, 188343711/10^8⟩
theorem cell698_ok : cell698.linearCheck = true ∨ cell698.check = true :=
  Or.inl (by decide +kernel)

def cell699 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 18, 35], ![6, 78, 186, 222, 426], 6544985/10^8, 196106415/10^8⟩
theorem cell699_ok : cell699.linearCheck = true ∨ cell699.check = true :=
  Or.inl (by decide +kernel)

def cell700 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 18, 36], ![6, 78, 186, 222, 438], 6544985/10^8, 205633938/10^8⟩
theorem cell700_ok : cell700.linearCheck = true ∨ cell700.check = true :=
  Or.inl (by decide +kernel)

def cell701 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 18, 37], ![6, 78, 186, 222, 450], 6544985/10^8, 216542453/10^8⟩
theorem cell701_ok : cell701.linearCheck = true ∨ cell701.check = true :=
  Or.inr (by decide +kernel)

def cell702 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 19, 34], ![6, 78, 186, 234, 414], 6544985/10^8, 175312724/10^8⟩
theorem cell702_ok : cell702.linearCheck = true ∨ cell702.check = true :=
  Or.inl (by decide +kernel)

def cell703 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 19, 35], ![6, 78, 186, 234, 426], 6544985/10^8, 183160642/10^8⟩
theorem cell703_ok : cell703.linearCheck = true ∨ cell703.check = true :=
  Or.inl (by decide +kernel)

def cell704 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 19, 36], ![6, 78, 186, 234, 438], 6544985/10^8, 192787681/10^8⟩
theorem cell704_ok : cell704.linearCheck = true ∨ cell704.check = true :=
  Or.inl (by decide +kernel)

def cell705 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 19, 37], ![6, 78, 186, 234, 450], 6544985/10^8, 203790166/10^8⟩
theorem cell705_ok : cell705.linearCheck = true ∨ cell705.check = true :=
  Or.inl (by decide +kernel)

def cell706 : QuadraticCell :=
  ⟨48, ![0, 6, 15, 19, 38], ![6, 78, 186, 234, 462], 6544985/10^8, 215785051/10^8⟩
theorem cell706_ok : cell706.linearCheck = true ∨ cell706.check = true :=
  Or.inr (by decide +kernel)

def cell707 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 27], ![6, 78, 198, 198, 330], 6544985/10^8, 213879860/10^8⟩
theorem cell707_ok : cell707.linearCheck = true ∨ cell707.check = true :=
  Or.inr (by decide +kernel)

def cell708 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 28], ![6, 78, 198, 198, 342], 6544985/10^8, 205299212/10^8⟩
theorem cell708_ok : cell708.linearCheck = true ∨ cell708.check = true :=
  Or.inl (by decide +kernel)

def cell709 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 29], ![6, 78, 198, 198, 354], 6544985/10^8, 198651391/10^8⟩
theorem cell709_ok : cell709.linearCheck = true ∨ cell709.check = true :=
  Or.inl (by decide +kernel)

def cell710 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 34], ![6, 78, 198, 198, 414], 6544985/10^8, 201824718/10^8⟩
theorem cell710_ok : cell710.linearCheck = true ∨ cell710.check = true :=
  Or.inl (by decide +kernel)

def cell711 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 35], ![6, 78, 198, 198, 426], 6544985/10^8, 209514669/10^8⟩
theorem cell711_ok : cell711.linearCheck = true ∨ cell711.check = true :=
  Or.inl (by decide +kernel)

def cell712 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 36], ![6, 78, 198, 198, 438], 6544985/10^8, 218954548/10^8⟩
theorem cell712_ok : cell712.linearCheck = true ∨ cell712.check = true :=
  Or.inr (by decide +kernel)

def cell713 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 16, 41], ![6, 78, 198, 198, 498], 6544985/10^8, 280196378/10^8⟩
theorem cell713_ok : cell713.linearCheck = true ∨ cell713.check = true :=
  Or.inl (by decide +kernel)

def cell714 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 26], ![6, 78, 198, 210, 318], 6544985/10^8, 213730918/10^8⟩
theorem cell714_ok : cell714.linearCheck = true ∨ cell714.check = true :=
  Or.inr (by decide +kernel)

def cell715 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 27], ![6, 78, 198, 210, 330], 6544985/10^8, 203279984/10^8⟩
theorem cell715_ok : cell715.linearCheck = true ∨ cell715.check = true :=
  Or.inl (by decide +kernel)

def cell716 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 28], ![6, 78, 198, 210, 342], 6544985/10^8, 194346573/10^8⟩
theorem cell716_ok : cell716.linearCheck = true ∨ cell716.check = true :=
  Or.inl (by decide +kernel)

def cell717 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 29], ![6, 78, 198, 210, 354], 6544985/10^8, 187310435/10^8⟩
theorem cell717_ok : cell717.linearCheck = true ∨ cell717.check = true :=
  Or.inl (by decide +kernel)

def cell718 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 34], ![6, 78, 198, 210, 414], 6544985/10^8, 188977310/10^8⟩
theorem cell718_ok : cell718.linearCheck = true ∨ cell718.check = true :=
  Or.inl (by decide +kernel)

def cell719 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 35], ![6, 78, 198, 210, 426], 6544985/10^8, 196554388/10^8⟩
theorem cell719_ok : cell719.linearCheck = true ∨ cell719.check = true :=
  Or.inl (by decide +kernel)

def cell720 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 36], ![6, 78, 198, 210, 438], 6544985/10^8, 205929200/10^8⟩
theorem cell720_ok : cell720.linearCheck = true ∨ cell720.check = true :=
  Or.inl (by decide +kernel)

def cell721 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 17, 37], ![6, 78, 198, 210, 450], 6544985/10^8, 216719833/10^8⟩
theorem cell721_ok : cell721.linearCheck = true ∨ cell721.check = true :=
  Or.inr (by decide +kernel)

def cell722 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 18, 38], ![6, 78, 198, 222, 462], 6544985/10^8, 215538715/10^8⟩
theorem cell722_ok : cell722.linearCheck = true ∨ cell722.check = true :=
  Or.inr (by decide +kernel)

def cell723 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 19, 38], ![6, 78, 198, 234, 462], 6544985/10^8, 202833434/10^8⟩
theorem cell723_ok : cell723.linearCheck = true ∨ cell723.check = true :=
  Or.inl (by decide +kernel)

def cell724 : QuadraticCell :=
  ⟨48, ![0, 6, 16, 19, 39], ![6, 78, 198, 234, 474], 6544985/10^8, 215448795/10^8⟩
theorem cell724_ok : cell724.linearCheck = true ∨ cell724.check = true :=
  Or.inr (by decide +kernel)

def cell725 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 26], ![6, 78, 210, 210, 318], 6544985/10^8, 203746653/10^8⟩
theorem cell725_ok : cell725.linearCheck = true ∨ cell725.check = true :=
  Or.inl (by decide +kernel)

def cell726 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 27], ![6, 78, 210, 210, 330], 6544985/10^8, 192984752/10^8⟩
theorem cell726_ok : cell726.linearCheck = true ∨ cell726.check = true :=
  Or.inl (by decide +kernel)

def cell727 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 28], ![6, 78, 210, 210, 342], 6544985/10^8, 183672588/10^8⟩
theorem cell727_ok : cell727.linearCheck = true ∨ cell727.check = true :=
  Or.inl (by decide +kernel)

def cell728 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 29], ![6, 78, 210, 210, 354], 6544985/10^8, 176210750/10^8⟩
theorem cell728_ok : cell728.linearCheck = true ∨ cell728.check = true :=
  Or.inl (by decide +kernel)

def cell729 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 34], ![6, 78, 210, 210, 414], 6544985/10^8, 176164230/10^8⟩
theorem cell729_ok : cell729.linearCheck = true ∨ cell729.check = true :=
  Or.inl (by decide +kernel)

def cell730 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 35], ![6, 78, 210, 210, 426], 6544985/10^8, 183611176/10^8⟩
theorem cell730_ok : cell730.linearCheck = true ∨ cell730.check = true :=
  Or.inl (by decide +kernel)

def cell731 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 36], ![6, 78, 210, 210, 438], 6544985/10^8, 192911332/10^8⟩
theorem cell731_ok : cell731.linearCheck = true ∨ cell731.check = true :=
  Or.inl (by decide +kernel)

def cell732 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 37], ![6, 78, 210, 210, 450], 6544985/10^8, 203664121/10^8⟩
theorem cell732_ok : cell732.linearCheck = true ∨ cell732.check = true :=
  Or.inl (by decide +kernel)

def cell733 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 17, 38], ![6, 78, 210, 210, 462], 6544985/10^8, 215483126/10^8⟩
theorem cell733_ok : cell733.linearCheck = true ∨ cell733.check = true :=
  Or.inr (by decide +kernel)

def cell734 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 18, 38], ![6, 78, 210, 222, 462], 6544985/10^8, 202463939/10^8⟩
theorem cell734_ok : cell734.linearCheck = true ∨ cell734.check = true :=
  Or.inl (by decide +kernel)

def cell735 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 18, 39], ![6, 78, 210, 222, 474], 6544985/10^8, 215021491/10^8⟩
theorem cell735_ok : cell735.linearCheck = true ∨ cell735.check = true :=
  Or.inr (by decide +kernel)

def cell736 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 19, 38], ![6, 78, 210, 234, 462], 6544985/10^8, 189754199/10^8⟩
theorem cell736_ok : cell736.linearCheck = true ∨ cell736.check = true :=
  Or.inl (by decide +kernel)

def cell737 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 19, 39], ![6, 78, 210, 234, 474], 6544985/10^8, 202368210/10^8⟩
theorem cell737_ok : cell737.linearCheck = true ∨ cell737.check = true :=
  Or.inl (by decide +kernel)

def cell738 : QuadraticCell :=
  ⟨48, ![0, 6, 17, 19, 40], ![6, 78, 210, 234, 486], 6544985/10^8, 215347810/10^8⟩
theorem cell738_ok : cell738.linearCheck = true ∨ cell738.check = true :=
  Or.inr (by decide +kernel)

def cell739 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 32, 42], ![6, 78, 366, 390, 510], 6544985/10^8, 274712063/10^8⟩
theorem cell739_ok : cell739.linearCheck = true ∨ cell739.check = true :=
  Or.inr (by decide +kernel)

def cell740 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 32, 43], ![6, 78, 366, 390, 522], 6544985/10^8, 276076778/10^8⟩
theorem cell740_ok : cell740.linearCheck = true ∨ cell740.check = true :=
  Or.inr (by decide +kernel)

def cell741 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 32, 44], ![6, 78, 366, 390, 534], 6544985/10^8, 276350082/10^8⟩
theorem cell741_ok : cell741.linearCheck = true ∨ cell741.check = true :=
  Or.inr (by decide +kernel)

def cell742 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 32, 45], ![6, 78, 366, 390, 546], 6544985/10^8, 275530532/10^8⟩
theorem cell742_ok : cell742.linearCheck = true ∨ cell742.check = true :=
  Or.inr (by decide +kernel)

def cell743 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 32, 46], ![6, 78, 366, 390, 558], 6544985/10^8, 273622451/10^8⟩
theorem cell743_ok : cell743.linearCheck = true ∨ cell743.check = true :=
  Or.inr (by decide +kernel)

def cell744 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 33, 42], ![6, 78, 366, 402, 510], 6544985/10^8, 287588806/10^8⟩
theorem cell744_ok : cell744.linearCheck = true ∨ cell744.check = true :=
  Or.inl (by decide +kernel)

def cell745 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 33, 43], ![6, 78, 366, 402, 522], 6544985/10^8, 289045948/10^8⟩
theorem cell745_ok : cell745.linearCheck = true ∨ cell745.check = true :=
  Or.inl (by decide +kernel)

def cell746 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 33, 44], ![6, 78, 366, 402, 534], 6544985/10^8, 289384186/10^8⟩
theorem cell746_ok : cell746.linearCheck = true ∨ cell746.check = true :=
  Or.inl (by decide +kernel)

def cell747 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 33, 45], ![6, 78, 366, 402, 546], 6544985/10^8, 288601652/10^8⟩
theorem cell747_ok : cell747.linearCheck = true ∨ cell747.check = true :=
  Or.inl (by decide +kernel)

def cell748 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 33, 46], ![6, 78, 366, 402, 558], 6544985/10^8, 286702666/10^8⟩
theorem cell748_ok : cell748.linearCheck = true ∨ cell748.check = true :=
  Or.inl (by decide +kernel)

def cell749 : QuadraticCell :=
  ⟨48, ![0, 6, 30, 33, 47], ![6, 78, 366, 402, 570], 6544985/10^8, 283697753/10^8⟩
theorem cell749_ok : cell749.linearCheck = true ∨ cell749.check = true :=
  Or.inl (by decide +kernel)

def cell750 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 32, 42], ![6, 78, 378, 390, 510], 6544985/10^8, 287751879/10^8⟩
theorem cell750_ok : cell750.linearCheck = true ∨ cell750.check = true :=
  Or.inl (by decide +kernel)

def cell751 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 32, 43], ![6, 78, 378, 390, 522], 6544985/10^8, 289055036/10^8⟩
theorem cell751_ok : cell751.linearCheck = true ∨ cell751.check = true :=
  Or.inl (by decide +kernel)

def cell752 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 32, 44], ![6, 78, 378, 390, 534], 6544985/10^8, 289238875/10^8⟩
theorem cell752_ok : cell752.linearCheck = true ∨ cell752.check = true :=
  Or.inl (by decide +kernel)

def cell753 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 32, 45], ![6, 78, 378, 390, 546], 6544985/10^8, 288302384/10^8⟩
theorem cell753_ok : cell753.linearCheck = true ∨ cell753.check = true :=
  Or.inl (by decide +kernel)

def cell754 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 32, 46], ![6, 78, 378, 390, 558], 6544985/10^8, 286250729/10^8⟩
theorem cell754_ok : cell754.linearCheck = true ∨ cell754.check = true :=
  Or.inl (by decide +kernel)

def cell755 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 32, 47], ![6, 78, 378, 390, 570], 6544985/10^8, 283095289/10^8⟩
theorem cell755_ok : cell755.linearCheck = true ∨ cell755.check = true :=
  Or.inl (by decide +kernel)

def cell756 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 33, 42], ![6, 78, 378, 402, 510], 6544985/10^8, 300619847/10^8⟩
theorem cell756_ok : cell756.linearCheck = true ∨ cell756.check = true :=
  Or.inl (by decide +kernel)

def cell757 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 33, 43], ![6, 78, 378, 402, 522], 6544985/10^8, 302014125/10^8⟩
theorem cell757_ok : cell757.linearCheck = true ∨ cell757.check = true :=
  Or.inl (by decide +kernel)

def cell758 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 33, 44], ![6, 78, 378, 402, 534], 6544985/10^8, 302263977/10^8⟩
theorem cell758_ok : cell758.linearCheck = true ∨ cell758.check = true :=
  Or.inl (by decide +kernel)

def cell759 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 33, 45], ![6, 78, 378, 402, 546], 6544985/10^8, 301367963/10^8⟩
theorem cell759_ok : cell759.linearCheck = true ∨ cell759.check = true :=
  Or.inl (by decide +kernel)

def cell760 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 33, 46], ![6, 78, 378, 402, 558], 6544985/10^8, 299331251/10^8⟩
theorem cell760_ok : cell760.linearCheck = true ∨ cell760.check = true :=
  Or.inl (by decide +kernel)

def cell761 : QuadraticCell :=
  ⟨48, ![0, 6, 31, 33, 47], ![6, 78, 378, 402, 570], 6544985/10^8, 296165648/10^8⟩
theorem cell761_ok : cell761.linearCheck = true ∨ cell761.check = true :=
  Or.inl (by decide +kernel)

def cell762 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 32, 42], ![6, 78, 390, 390, 510], 6544985/10^8, 300814467/10^8⟩
theorem cell762_ok : cell762.linearCheck = true ∨ cell762.check = true :=
  Or.inl (by decide +kernel)

def cell763 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 32, 43], ![6, 78, 390, 390, 522], 6544985/10^8, 302135202/10^8⟩
theorem cell763_ok : cell763.linearCheck = true ∨ cell763.check = true :=
  Or.inl (by decide +kernel)

def cell764 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 32, 44], ![6, 78, 390, 390, 534], 6544985/10^8, 302311088/10^8⟩
theorem cell764_ok : cell764.linearCheck = true ∨ cell764.check = true :=
  Or.inl (by decide +kernel)

def cell765 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 32, 45], ![6, 78, 390, 390, 546], 6544985/10^8, 301341110/10^8⟩
theorem cell765_ok : cell765.linearCheck = true ∨ cell765.check = true :=
  Or.inl (by decide +kernel)

def cell766 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 33, 42], ![6, 78, 390, 402, 510], 6544985/10^8, 313687377/10^8⟩
theorem cell766_ok : cell766.linearCheck = true ∨ cell766.check = true :=
  Or.inl (by decide +kernel)

def cell767 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 33, 43], ![6, 78, 390, 402, 522], 6544985/10^8, 315094710/10^8⟩
theorem cell767_ok : cell767.linearCheck = true ∨ cell767.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell384, cell385, cell386, cell387, cell388, cell389, cell390, cell391, cell392, cell393, cell394, cell395]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell384_ok
  · exact cell385_ok
  · exact cell386_ok
  · exact cell387_ok
  · exact cell388_ok
  · exact cell389_ok
  · exact cell390_ok
  · exact cell391_ok
  · exact cell392_ok
  · exact cell393_ok
  · exact cell394_ok
  · exact cell395_ok

def part1 : List QuadraticCell := [cell396, cell397, cell398, cell399, cell400, cell401, cell402, cell403, cell404, cell405, cell406, cell407]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell396_ok
  · exact cell397_ok
  · exact cell398_ok
  · exact cell399_ok
  · exact cell400_ok
  · exact cell401_ok
  · exact cell402_ok
  · exact cell403_ok
  · exact cell404_ok
  · exact cell405_ok
  · exact cell406_ok
  · exact cell407_ok

def part2 : List QuadraticCell := [cell408, cell409, cell410, cell411, cell412, cell413, cell414, cell415, cell416, cell417, cell418, cell419]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell408_ok
  · exact cell409_ok
  · exact cell410_ok
  · exact cell411_ok
  · exact cell412_ok
  · exact cell413_ok
  · exact cell414_ok
  · exact cell415_ok
  · exact cell416_ok
  · exact cell417_ok
  · exact cell418_ok
  · exact cell419_ok

def part3 : List QuadraticCell := [cell420, cell421, cell422, cell423, cell424, cell425, cell426, cell427, cell428, cell429, cell430, cell431]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell420_ok
  · exact cell421_ok
  · exact cell422_ok
  · exact cell423_ok
  · exact cell424_ok
  · exact cell425_ok
  · exact cell426_ok
  · exact cell427_ok
  · exact cell428_ok
  · exact cell429_ok
  · exact cell430_ok
  · exact cell431_ok

def part4 : List QuadraticCell := [cell432, cell433, cell434, cell435, cell436, cell437, cell438, cell439, cell440, cell441, cell442, cell443]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell432_ok
  · exact cell433_ok
  · exact cell434_ok
  · exact cell435_ok
  · exact cell436_ok
  · exact cell437_ok
  · exact cell438_ok
  · exact cell439_ok
  · exact cell440_ok
  · exact cell441_ok
  · exact cell442_ok
  · exact cell443_ok

def part5 : List QuadraticCell := [cell444, cell445, cell446, cell447, cell448, cell449, cell450, cell451, cell452, cell453, cell454, cell455]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell444_ok
  · exact cell445_ok
  · exact cell446_ok
  · exact cell447_ok
  · exact cell448_ok
  · exact cell449_ok
  · exact cell450_ok
  · exact cell451_ok
  · exact cell452_ok
  · exact cell453_ok
  · exact cell454_ok
  · exact cell455_ok

def part6 : List QuadraticCell := [cell456, cell457, cell458, cell459, cell460, cell461, cell462, cell463, cell464, cell465, cell466, cell467]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell456_ok
  · exact cell457_ok
  · exact cell458_ok
  · exact cell459_ok
  · exact cell460_ok
  · exact cell461_ok
  · exact cell462_ok
  · exact cell463_ok
  · exact cell464_ok
  · exact cell465_ok
  · exact cell466_ok
  · exact cell467_ok

def part7 : List QuadraticCell := [cell468, cell469, cell470, cell471, cell472, cell473, cell474, cell475, cell476, cell477, cell478, cell479]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell468_ok
  · exact cell469_ok
  · exact cell470_ok
  · exact cell471_ok
  · exact cell472_ok
  · exact cell473_ok
  · exact cell474_ok
  · exact cell475_ok
  · exact cell476_ok
  · exact cell477_ok
  · exact cell478_ok
  · exact cell479_ok

def part8 : List QuadraticCell := [cell480, cell481, cell482, cell483, cell484, cell485, cell486, cell487, cell488, cell489, cell490, cell491]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell480_ok
  · exact cell481_ok
  · exact cell482_ok
  · exact cell483_ok
  · exact cell484_ok
  · exact cell485_ok
  · exact cell486_ok
  · exact cell487_ok
  · exact cell488_ok
  · exact cell489_ok
  · exact cell490_ok
  · exact cell491_ok

def part9 : List QuadraticCell := [cell492, cell493, cell494, cell495, cell496, cell497, cell498, cell499, cell500, cell501, cell502, cell503]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell492_ok
  · exact cell493_ok
  · exact cell494_ok
  · exact cell495_ok
  · exact cell496_ok
  · exact cell497_ok
  · exact cell498_ok
  · exact cell499_ok
  · exact cell500_ok
  · exact cell501_ok
  · exact cell502_ok
  · exact cell503_ok

def part10 : List QuadraticCell := [cell504, cell505, cell506, cell507, cell508, cell509, cell510, cell511, cell512, cell513, cell514, cell515]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell504_ok
  · exact cell505_ok
  · exact cell506_ok
  · exact cell507_ok
  · exact cell508_ok
  · exact cell509_ok
  · exact cell510_ok
  · exact cell511_ok
  · exact cell512_ok
  · exact cell513_ok
  · exact cell514_ok
  · exact cell515_ok

def part11 : List QuadraticCell := [cell516, cell517, cell518, cell519, cell520, cell521, cell522, cell523, cell524, cell525, cell526, cell527]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell516_ok
  · exact cell517_ok
  · exact cell518_ok
  · exact cell519_ok
  · exact cell520_ok
  · exact cell521_ok
  · exact cell522_ok
  · exact cell523_ok
  · exact cell524_ok
  · exact cell525_ok
  · exact cell526_ok
  · exact cell527_ok

def part12 : List QuadraticCell := [cell528, cell529, cell530, cell531, cell532, cell533, cell534, cell535, cell536, cell537, cell538, cell539]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell528_ok
  · exact cell529_ok
  · exact cell530_ok
  · exact cell531_ok
  · exact cell532_ok
  · exact cell533_ok
  · exact cell534_ok
  · exact cell535_ok
  · exact cell536_ok
  · exact cell537_ok
  · exact cell538_ok
  · exact cell539_ok

def part13 : List QuadraticCell := [cell540, cell541, cell542, cell543, cell544, cell545, cell546, cell547, cell548, cell549, cell550, cell551]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell540_ok
  · exact cell541_ok
  · exact cell542_ok
  · exact cell543_ok
  · exact cell544_ok
  · exact cell545_ok
  · exact cell546_ok
  · exact cell547_ok
  · exact cell548_ok
  · exact cell549_ok
  · exact cell550_ok
  · exact cell551_ok

def part14 : List QuadraticCell := [cell552, cell553, cell554, cell555, cell556, cell557, cell558, cell559, cell560, cell561, cell562, cell563]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell552_ok
  · exact cell553_ok
  · exact cell554_ok
  · exact cell555_ok
  · exact cell556_ok
  · exact cell557_ok
  · exact cell558_ok
  · exact cell559_ok
  · exact cell560_ok
  · exact cell561_ok
  · exact cell562_ok
  · exact cell563_ok

def part15 : List QuadraticCell := [cell564, cell565, cell566, cell567, cell568, cell569, cell570, cell571, cell572, cell573, cell574, cell575]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell564_ok
  · exact cell565_ok
  · exact cell566_ok
  · exact cell567_ok
  · exact cell568_ok
  · exact cell569_ok
  · exact cell570_ok
  · exact cell571_ok
  · exact cell572_ok
  · exact cell573_ok
  · exact cell574_ok
  · exact cell575_ok

def part16 : List QuadraticCell := [cell576, cell577, cell578, cell579, cell580, cell581, cell582, cell583, cell584, cell585, cell586, cell587]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell576_ok
  · exact cell577_ok
  · exact cell578_ok
  · exact cell579_ok
  · exact cell580_ok
  · exact cell581_ok
  · exact cell582_ok
  · exact cell583_ok
  · exact cell584_ok
  · exact cell585_ok
  · exact cell586_ok
  · exact cell587_ok

def part17 : List QuadraticCell := [cell588, cell589, cell590, cell591, cell592, cell593, cell594, cell595, cell596, cell597, cell598, cell599]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell588_ok
  · exact cell589_ok
  · exact cell590_ok
  · exact cell591_ok
  · exact cell592_ok
  · exact cell593_ok
  · exact cell594_ok
  · exact cell595_ok
  · exact cell596_ok
  · exact cell597_ok
  · exact cell598_ok
  · exact cell599_ok

def part18 : List QuadraticCell := [cell600, cell601, cell602, cell603, cell604, cell605, cell606, cell607, cell608, cell609, cell610, cell611]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell600_ok
  · exact cell601_ok
  · exact cell602_ok
  · exact cell603_ok
  · exact cell604_ok
  · exact cell605_ok
  · exact cell606_ok
  · exact cell607_ok
  · exact cell608_ok
  · exact cell609_ok
  · exact cell610_ok
  · exact cell611_ok

def part19 : List QuadraticCell := [cell612, cell613, cell614, cell615, cell616, cell617, cell618, cell619, cell620, cell621, cell622, cell623]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell612_ok
  · exact cell613_ok
  · exact cell614_ok
  · exact cell615_ok
  · exact cell616_ok
  · exact cell617_ok
  · exact cell618_ok
  · exact cell619_ok
  · exact cell620_ok
  · exact cell621_ok
  · exact cell622_ok
  · exact cell623_ok

def part20 : List QuadraticCell := [cell624, cell625, cell626, cell627, cell628, cell629, cell630, cell631, cell632, cell633, cell634, cell635]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell624_ok
  · exact cell625_ok
  · exact cell626_ok
  · exact cell627_ok
  · exact cell628_ok
  · exact cell629_ok
  · exact cell630_ok
  · exact cell631_ok
  · exact cell632_ok
  · exact cell633_ok
  · exact cell634_ok
  · exact cell635_ok

def part21 : List QuadraticCell := [cell636, cell637, cell638, cell639, cell640, cell641, cell642, cell643, cell644, cell645, cell646, cell647]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell636_ok
  · exact cell637_ok
  · exact cell638_ok
  · exact cell639_ok
  · exact cell640_ok
  · exact cell641_ok
  · exact cell642_ok
  · exact cell643_ok
  · exact cell644_ok
  · exact cell645_ok
  · exact cell646_ok
  · exact cell647_ok

def part22 : List QuadraticCell := [cell648, cell649, cell650, cell651, cell652, cell653, cell654, cell655, cell656, cell657, cell658, cell659]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell648_ok
  · exact cell649_ok
  · exact cell650_ok
  · exact cell651_ok
  · exact cell652_ok
  · exact cell653_ok
  · exact cell654_ok
  · exact cell655_ok
  · exact cell656_ok
  · exact cell657_ok
  · exact cell658_ok
  · exact cell659_ok

def part23 : List QuadraticCell := [cell660, cell661, cell662, cell663, cell664, cell665, cell666, cell667, cell668, cell669, cell670, cell671]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell660_ok
  · exact cell661_ok
  · exact cell662_ok
  · exact cell663_ok
  · exact cell664_ok
  · exact cell665_ok
  · exact cell666_ok
  · exact cell667_ok
  · exact cell668_ok
  · exact cell669_ok
  · exact cell670_ok
  · exact cell671_ok

def part24 : List QuadraticCell := [cell672, cell673, cell674, cell675, cell676, cell677, cell678, cell679, cell680, cell681, cell682, cell683]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell672_ok
  · exact cell673_ok
  · exact cell674_ok
  · exact cell675_ok
  · exact cell676_ok
  · exact cell677_ok
  · exact cell678_ok
  · exact cell679_ok
  · exact cell680_ok
  · exact cell681_ok
  · exact cell682_ok
  · exact cell683_ok

def part25 : List QuadraticCell := [cell684, cell685, cell686, cell687, cell688, cell689, cell690, cell691, cell692, cell693, cell694, cell695]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell684_ok
  · exact cell685_ok
  · exact cell686_ok
  · exact cell687_ok
  · exact cell688_ok
  · exact cell689_ok
  · exact cell690_ok
  · exact cell691_ok
  · exact cell692_ok
  · exact cell693_ok
  · exact cell694_ok
  · exact cell695_ok

def part26 : List QuadraticCell := [cell696, cell697, cell698, cell699, cell700, cell701, cell702, cell703, cell704, cell705, cell706, cell707]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell696_ok
  · exact cell697_ok
  · exact cell698_ok
  · exact cell699_ok
  · exact cell700_ok
  · exact cell701_ok
  · exact cell702_ok
  · exact cell703_ok
  · exact cell704_ok
  · exact cell705_ok
  · exact cell706_ok
  · exact cell707_ok

def part27 : List QuadraticCell := [cell708, cell709, cell710, cell711, cell712, cell713, cell714, cell715, cell716, cell717, cell718, cell719]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell708_ok
  · exact cell709_ok
  · exact cell710_ok
  · exact cell711_ok
  · exact cell712_ok
  · exact cell713_ok
  · exact cell714_ok
  · exact cell715_ok
  · exact cell716_ok
  · exact cell717_ok
  · exact cell718_ok
  · exact cell719_ok

def part28 : List QuadraticCell := [cell720, cell721, cell722, cell723, cell724, cell725, cell726, cell727, cell728, cell729, cell730, cell731]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell720_ok
  · exact cell721_ok
  · exact cell722_ok
  · exact cell723_ok
  · exact cell724_ok
  · exact cell725_ok
  · exact cell726_ok
  · exact cell727_ok
  · exact cell728_ok
  · exact cell729_ok
  · exact cell730_ok
  · exact cell731_ok

def part29 : List QuadraticCell := [cell732, cell733, cell734, cell735, cell736, cell737, cell738, cell739, cell740, cell741, cell742, cell743]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell732_ok
  · exact cell733_ok
  · exact cell734_ok
  · exact cell735_ok
  · exact cell736_ok
  · exact cell737_ok
  · exact cell738_ok
  · exact cell739_ok
  · exact cell740_ok
  · exact cell741_ok
  · exact cell742_ok
  · exact cell743_ok

def part30 : List QuadraticCell := [cell744, cell745, cell746, cell747, cell748, cell749, cell750, cell751, cell752, cell753, cell754, cell755]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell744_ok
  · exact cell745_ok
  · exact cell746_ok
  · exact cell747_ok
  · exact cell748_ok
  · exact cell749_ok
  · exact cell750_ok
  · exact cell751_ok
  · exact cell752_ok
  · exact cell753_ok
  · exact cell754_ok
  · exact cell755_ok

def part31 : List QuadraticCell := [cell756, cell757, cell758, cell759, cell760, cell761, cell762, cell763, cell764, cell765, cell766, cell767]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell756_ok
  · exact cell757_ok
  · exact cell758_ok
  · exact cell759_ok
  · exact cell760_ok
  · exact cell761_ok
  · exact cell762_ok
  · exact cell763_ok
  · exact cell764_ok
  · exact cell765_ok
  · exact cell766_ok
  · exact cell767_ok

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
end Profiles48_384_768
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_384_768.all_physical
