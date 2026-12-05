module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_384_768

def cell384 : QuadraticCell :=
  ⟨24, ![0, 1, 6, 19, 21], ![12, 36, 156, 468, 516], 13089970/10^8, 396093385/10^8⟩
theorem cell384_ok : cell384.linearCheck = true ∨ cell384.check = true :=
  Or.inl (by decide +kernel)

def cell385 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 7, 20], ![12, 36, 180, 180, 492], 13089970/10^8, 317300302/10^8⟩
theorem cell385_ok : cell385.linearCheck = true ∨ cell385.check = true :=
  Or.inl (by decide +kernel)

def cell386 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 7, 21], ![12, 36, 180, 180, 516], 13089970/10^8, 342539183/10^8⟩
theorem cell386_ok : cell386.linearCheck = true ∨ cell386.check = true :=
  Or.inl (by decide +kernel)

def cell387 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 8, 21], ![12, 36, 180, 204, 516], 13089970/10^8, 316436470/10^8⟩
theorem cell387_ok : cell387.linearCheck = true ∨ cell387.check = true :=
  Or.inl (by decide +kernel)

def cell388 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 8, 22], ![12, 36, 180, 204, 540], 13089970/10^8, 339469369/10^8⟩
theorem cell388_ok : cell388.linearCheck = true ∨ cell388.check = true :=
  Or.inl (by decide +kernel)

def cell389 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 8, 23], ![12, 36, 180, 204, 564], 13089970/10^8, 359287695/10^8⟩
theorem cell389_ok : cell389.linearCheck = true ∨ cell389.check = true :=
  Or.inl (by decide +kernel)

def cell390 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 9, 16], ![12, 36, 180, 228, 396], 13089970/10^8, 176045278/10^8⟩
theorem cell390_ok : cell390.linearCheck = true ∨ cell390.check = true :=
  Or.inl (by decide +kernel)

def cell391 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 9, 17], ![12, 36, 180, 228, 420], 13089970/10^8, 192350846/10^8⟩
theorem cell391_ok : cell391.linearCheck = true ∨ cell391.check = true :=
  Or.inr (by decide +kernel)

def cell392 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 9, 22], ![12, 36, 180, 228, 540], 13089970/10^8, 313983826/10^8⟩
theorem cell392_ok : cell392.linearCheck = true ∨ cell392.check = true :=
  Or.inl (by decide +kernel)

def cell393 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 9, 23], ![12, 36, 180, 228, 564], 13089970/10^8, 333547110/10^8⟩
theorem cell393_ok : cell393.linearCheck = true ∨ cell393.check = true :=
  Or.inl (by decide +kernel)

def cell394 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 14, 16], ![12, 36, 180, 348, 396], 13089970/10^8, 135996511/10^8⟩
theorem cell394_ok : cell394.linearCheck = true ∨ cell394.check = true :=
  Or.inl (by decide +kernel)

def cell395 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 14, 17], ![12, 36, 180, 348, 420], 13089970/10^8, 161700976/10^8⟩
theorem cell395_ok : cell395.linearCheck = true ∨ cell395.check = true :=
  Or.inl (by decide +kernel)

def cell396 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 15, 16], ![12, 36, 180, 372, 396], 13089970/10^8, 156645011/10^8⟩
theorem cell396_ok : cell396.linearCheck = true ∨ cell396.check = true :=
  Or.inl (by decide +kernel)

def cell397 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 15, 17], ![12, 36, 180, 372, 420], 13089970/10^8, 182675061/10^8⟩
theorem cell397_ok : cell397.linearCheck = true ∨ cell397.check = true :=
  Or.inr (by decide +kernel)

def cell398 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 16, 16], ![12, 36, 180, 396, 396], 13089970/10^8, 181436147/10^8⟩
theorem cell398_ok : cell398.linearCheck = true ∨ cell398.check = true :=
  Or.inr (by decide +kernel)

def cell399 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 18, 19], ![12, 36, 180, 444, 468], 13089970/10^8, 308316635/10^8⟩
theorem cell399_ok : cell399.linearCheck = true ∨ cell399.check = true :=
  Or.inr (by decide +kernel)

def cell400 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 18, 20], ![12, 36, 180, 444, 492], 13089970/10^8, 329035230/10^8⟩
theorem cell400_ok : cell400.linearCheck = true ∨ cell400.check = true :=
  Or.inl (by decide +kernel)

def cell401 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 18, 21], ![12, 36, 180, 444, 516], 13089970/10^8, 346036720/10^8⟩
theorem cell401_ok : cell401.linearCheck = true ∨ cell401.check = true :=
  Or.inl (by decide +kernel)

def cell402 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 19, 19], ![12, 36, 180, 468, 468], 13089970/10^8, 332347791/10^8⟩
theorem cell402_ok : cell402.linearCheck = true ∨ cell402.check = true :=
  Or.inl (by decide +kernel)

def cell403 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 19, 20], ![12, 36, 180, 468, 492], 13089970/10^8, 353520316/10^8⟩
theorem cell403_ok : cell403.linearCheck = true ∨ cell403.check = true :=
  Or.inl (by decide +kernel)

def cell404 : QuadraticCell :=
  ⟨24, ![0, 1, 7, 19, 21], ![12, 36, 180, 468, 516], 13089970/10^8, 370990845/10^8⟩
theorem cell404_ok : cell404.linearCheck = true ∨ cell404.check = true :=
  Or.inl (by decide +kernel)

def cell405 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 8, 16], ![12, 36, 204, 204, 396], 13089970/10^8, 176425568/10^8⟩
theorem cell405_ok : cell405.linearCheck = true ∨ cell405.check = true :=
  Or.inl (by decide +kernel)

def cell406 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 8, 17], ![12, 36, 204, 204, 420], 13089970/10^8, 191965126/10^8⟩
theorem cell406_ok : cell406.linearCheck = true ∨ cell406.check = true :=
  Or.inr (by decide +kernel)

def cell407 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 8, 22], ![12, 36, 204, 204, 540], 13089970/10^8, 313402303/10^8⟩
theorem cell407_ok : cell407.linearCheck = true ∨ cell407.check = true :=
  Or.inl (by decide +kernel)

def cell408 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 8, 23], ![12, 36, 204, 204, 564], 13089970/10^8, 333324820/10^8⟩
theorem cell408_ok : cell408.linearCheck = true ∨ cell408.check = true :=
  Or.inl (by decide +kernel)

def cell409 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 9, 16], ![12, 36, 204, 228, 396], 13089970/10^8, 150367962/10^8⟩
theorem cell409_ok : cell409.linearCheck = true ∨ cell409.check = true :=
  Or.inl (by decide +kernel)

def cell410 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 9, 17], ![12, 36, 204, 228, 420], 13089970/10^8, 166293923/10^8⟩
theorem cell410_ok : cell410.linearCheck = true ∨ cell410.check = true :=
  Or.inl (by decide +kernel)

def cell411 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 9, 18], ![12, 36, 204, 228, 444], 13089970/10^8, 188558236/10^8⟩
theorem cell411_ok : cell411.linearCheck = true ∨ cell411.check = true :=
  Or.inr (by decide +kernel)

def cell412 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 9, 23], ![12, 36, 204, 228, 564], 13089970/10^8, 307551601/10^8⟩
theorem cell412_ok : cell412.linearCheck = true ∨ cell412.check = true :=
  Or.inr (by decide +kernel)

def cell413 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 10, 18], ![12, 36, 204, 252, 444], 13089970/10^8, 166635241/10^8⟩
theorem cell413_ok : cell413.linearCheck = true ∨ cell413.check = true :=
  Or.inl (by decide +kernel)

def cell414 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 10, 19], ![12, 36, 204, 252, 468], 13089970/10^8, 192413788/10^8⟩
theorem cell414_ok : cell414.linearCheck = true ∨ cell414.check = true :=
  Or.inr (by decide +kernel)

def cell415 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 11, 18], ![12, 36, 204, 276, 444], 13089970/10^8, 151277436/10^8⟩
theorem cell415_ok : cell415.linearCheck = true ∨ cell415.check = true :=
  Or.inl (by decide +kernel)

def cell416 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 11, 19], ![12, 36, 204, 276, 468], 13089970/10^8, 177367251/10^8⟩
theorem cell416_ok : cell416.linearCheck = true ∨ cell416.check = true :=
  Or.inl (by decide +kernel)

def cell417 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 16, 16], ![12, 36, 204, 396, 396], 13089970/10^8, 163345605/10^8⟩
theorem cell417_ok : cell417.linearCheck = true ∨ cell417.check = true :=
  Or.inl (by decide +kernel)

def cell418 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 16, 17], ![12, 36, 204, 396, 420], 13089970/10^8, 189386026/10^8⟩
theorem cell418_ok : cell418.linearCheck = true ∨ cell418.check = true :=
  Or.inr (by decide +kernel)

def cell419 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 20, 20], ![12, 36, 204, 492, 492], 13089970/10^8, 353520316/10^8⟩
theorem cell419_ok : cell419.linearCheck = true ∨ cell419.check = true :=
  Or.inl (by decide +kernel)

def cell420 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 20, 21], ![12, 36, 204, 492, 516], 13089970/10^8, 370990845/10^8⟩
theorem cell420_ok : cell420.linearCheck = true ∨ cell420.check = true :=
  Or.inl (by decide +kernel)

def cell421 : QuadraticCell :=
  ⟨24, ![0, 1, 8, 21, 21], ![12, 36, 204, 516, 516], 13089970/10^8, 389428770/10^8⟩
theorem cell421_ok : cell421.linearCheck = true ∨ cell421.check = true :=
  Or.inl (by decide +kernel)

def cell422 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 9, 16], ![12, 36, 228, 228, 396], 13089970/10^8, 124330341/10^8⟩
theorem cell422_ok : cell422.linearCheck = true ∨ cell422.check = true :=
  Or.inl (by decide +kernel)

def cell423 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 9, 17], ![12, 36, 228, 228, 420], 13089970/10^8, 140782438/10^8⟩
theorem cell423_ok : cell423.linearCheck = true ∨ cell423.check = true :=
  Or.inl (by decide +kernel)

def cell424 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 9, 18], ![12, 36, 228, 228, 444], 13089970/10^8, 163574054/10^8⟩
theorem cell424_ok : cell424.linearCheck = true ∨ cell424.check = true :=
  Or.inl (by decide +kernel)

def cell425 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 9, 19], ![12, 36, 228, 228, 468], 13089970/10^8, 189197339/10^8⟩
theorem cell425_ok : cell425.linearCheck = true ∨ cell425.check = true :=
  Or.inr (by decide +kernel)

def cell426 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 10, 18], ![12, 36, 228, 252, 444], 13089970/10^8, 142429251/10^8⟩
theorem cell426_ok : cell426.linearCheck = true ∨ cell426.check = true :=
  Or.inl (by decide +kernel)

def cell427 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 10, 19], ![12, 36, 228, 252, 468], 13089970/10^8, 168408699/10^8⟩
theorem cell427_ok : cell427.linearCheck = true ∨ cell427.check = true :=
  Or.inl (by decide +kernel)

def cell428 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 10, 20], ![12, 36, 228, 252, 492], 13089970/10^8, 194182052/10^8⟩
theorem cell428_ok : cell428.linearCheck = true ∨ cell428.check = true :=
  Or.inr (by decide +kernel)

def cell429 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 11, 18], ![12, 36, 228, 276, 444], 13089970/10^8, 128778937/10^8⟩
theorem cell429_ok : cell429.linearCheck = true ∨ cell429.check = true :=
  Or.inl (by decide +kernel)

def cell430 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 11, 19], ![12, 36, 228, 276, 468], 13089970/10^8, 154848086/10^8⟩
theorem cell430_ok : cell430.linearCheck = true ∨ cell430.check = true :=
  Or.inl (by decide +kernel)

def cell431 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 11, 20], ![12, 36, 228, 276, 492], 13089970/10^8, 179887036/10^8⟩
theorem cell431_ok : cell431.linearCheck = true ∨ cell431.check = true :=
  Or.inr (by decide +kernel)

def cell432 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 11, 21], ![12, 36, 228, 276, 516], 13089970/10^8, 202872084/10^8⟩
theorem cell432_ok : cell432.linearCheck = true ∨ cell432.check = true :=
  Or.inr (by decide +kernel)

def cell433 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 16, 16], ![12, 36, 228, 396, 396], 13089970/10^8, 153855230/10^8⟩
theorem cell433_ok : cell433.linearCheck = true ∨ cell433.check = true :=
  Or.inl (by decide +kernel)

def cell434 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 16, 17], ![12, 36, 228, 396, 420], 13089970/10^8, 179374549/10^8⟩
theorem cell434_ok : cell434.linearCheck = true ∨ cell434.check = true :=
  Or.inl (by decide +kernel)

def cell435 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 20, 20], ![12, 36, 228, 492, 492], 13089970/10^8, 337167597/10^8⟩
theorem cell435_ok : cell435.linearCheck = true ∨ cell435.check = true :=
  Or.inl (by decide +kernel)

def cell436 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 20, 21], ![12, 36, 228, 492, 516], 13089970/10^8, 353520316/10^8⟩
theorem cell436_ok : cell436.linearCheck = true ∨ cell436.check = true :=
  Or.inl (by decide +kernel)

def cell437 : QuadraticCell :=
  ⟨24, ![0, 1, 9, 21, 21], ![12, 36, 228, 516, 516], 13089970/10^8, 370990845/10^8⟩
theorem cell437_ok : cell437.linearCheck = true ∨ cell437.check = true :=
  Or.inl (by decide +kernel)

def cell438 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 10, 20], ![12, 36, 252, 252, 492], 13089970/10^8, 174513980/10^8⟩
theorem cell438_ok : cell438.linearCheck = true ∨ cell438.check = true :=
  Or.inl (by decide +kernel)

def cell439 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 10, 21], ![12, 36, 252, 252, 516], 13089970/10^8, 197779436/10^8⟩
theorem cell439_ok : cell439.linearCheck = true ∨ cell439.check = true :=
  Or.inr (by decide +kernel)

def cell440 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 11, 20], ![12, 36, 252, 276, 492], 13089970/10^8, 162555623/10^8⟩
theorem cell440_ok : cell440.linearCheck = true ∨ cell440.check = true :=
  Or.inl (by decide +kernel)

def cell441 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 11, 21], ![12, 36, 252, 276, 516], 13089970/10^8, 184134578/10^8⟩
theorem cell441_ok : cell441.linearCheck = true ∨ cell441.check = true :=
  Or.inr (by decide +kernel)

def cell442 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 11, 22], ![12, 36, 252, 276, 540], 13089970/10^8, 202872084/10^8⟩
theorem cell442_ok : cell442.linearCheck = true ∨ cell442.check = true :=
  Or.inr (by decide +kernel)

def cell443 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 12, 20], ![12, 36, 252, 300, 492], 13089970/10^8, 160900485/10^8⟩
theorem cell443_ok : cell443.linearCheck = true ∨ cell443.check = true :=
  Or.inl (by decide +kernel)

def cell444 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 12, 21], ![12, 36, 252, 300, 516], 13089970/10^8, 180017818/10^8⟩
theorem cell444_ok : cell444.linearCheck = true ∨ cell444.check = true :=
  Or.inr (by decide +kernel)

def cell445 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 12, 22], ![12, 36, 252, 300, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell445_ok : cell445.linearCheck = true ∨ cell445.check = true :=
  Or.inr (by decide +kernel)

def cell446 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 12, 23], ![12, 36, 252, 300, 564], 13089970/10^8, 209018548/10^8⟩
theorem cell446_ok : cell446.linearCheck = true ∨ cell446.check = true :=
  Or.inr (by decide +kernel)

def cell447 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 13, 20], ![12, 36, 252, 324, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell447_ok : cell447.linearCheck = true ∨ cell447.check = true :=
  Or.inl (by decide +kernel)

def cell448 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 13, 21], ![12, 36, 252, 324, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell448_ok : cell448.linearCheck = true ∨ cell448.check = true :=
  Or.inr (by decide +kernel)

def cell449 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 13, 22], ![12, 36, 252, 324, 540], 13089970/10^8, 199571785/10^8⟩
theorem cell449_ok : cell449.linearCheck = true ∨ cell449.check = true :=
  Or.inr (by decide +kernel)

def cell450 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 13, 23], ![12, 36, 252, 324, 564], 13089970/10^8, 209427066/10^8⟩
theorem cell450_ok : cell450.linearCheck = true ∨ cell450.check = true :=
  Or.inr (by decide +kernel)

def cell451 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 16, 16], ![12, 36, 252, 396, 396], 13089970/10^8, 155219721/10^8⟩
theorem cell451_ok : cell451.linearCheck = true ∨ cell451.check = true :=
  Or.inl (by decide +kernel)

def cell452 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 16, 17], ![12, 36, 252, 396, 420], 13089970/10^8, 179566692/10^8⟩
theorem cell452_ok : cell452.linearCheck = true ∨ cell452.check = true :=
  Or.inr (by decide +kernel)

def cell453 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 20, 20], ![12, 36, 252, 492, 492], 13089970/10^8, 328248341/10^8⟩
theorem cell453_ok : cell453.linearCheck = true ∨ cell453.check = true :=
  Or.inl (by decide +kernel)

def cell454 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 20, 21], ![12, 36, 252, 492, 516], 13089970/10^8, 343110878/10^8⟩
theorem cell454_ok : cell454.linearCheck = true ∨ cell454.check = true :=
  Or.inl (by decide +kernel)

def cell455 : QuadraticCell :=
  ⟨24, ![0, 1, 10, 21, 21], ![12, 36, 252, 516, 516], 13089970/10^8, 359257766/10^8⟩
theorem cell455_ok : cell455.linearCheck = true ∨ cell455.check = true :=
  Or.inl (by decide +kernel)

def cell456 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 11, 20], ![12, 36, 276, 276, 492], 13089970/10^8, 154131435/10^8⟩
theorem cell456_ok : cell456.linearCheck = true ∨ cell456.check = true :=
  Or.inl (by decide +kernel)

def cell457 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 11, 21], ![12, 36, 276, 276, 516], 13089970/10^8, 173370549/10^8⟩
theorem cell457_ok : cell457.linearCheck = true ∨ cell457.check = true :=
  Or.inl (by decide +kernel)

def cell458 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 11, 22], ![12, 36, 276, 276, 540], 13089970/10^8, 189716531/10^8⟩
theorem cell458_ok : cell458.linearCheck = true ∨ cell458.check = true :=
  Or.inr (by decide +kernel)

def cell459 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 11, 23], ![12, 36, 276, 276, 564], 13089970/10^8, 202872084/10^8⟩
theorem cell459_ok : cell459.linearCheck = true ∨ cell459.check = true :=
  Or.inr (by decide +kernel)

def cell460 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 12, 20], ![12, 36, 276, 300, 492], 13089970/10^8, 156645011/10^8⟩
theorem cell460_ok : cell460.linearCheck = true ∨ cell460.check = true :=
  Or.inl (by decide +kernel)

def cell461 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 12, 21], ![12, 36, 276, 300, 516], 13089970/10^8, 172843120/10^8⟩
theorem cell461_ok : cell461.linearCheck = true ∨ cell461.check = true :=
  Or.inl (by decide +kernel)

def cell462 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 12, 22], ![12, 36, 276, 300, 540], 13089970/10^8, 186089750/10^8⟩
theorem cell462_ok : cell462.linearCheck = true ∨ cell462.check = true :=
  Or.inr (by decide +kernel)

def cell463 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 12, 23], ![12, 36, 276, 300, 564], 13089970/10^8, 196157056/10^8⟩
theorem cell463_ok : cell463.linearCheck = true ∨ cell463.check = true :=
  Or.inr (by decide +kernel)

def cell464 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 13, 20], ![12, 36, 276, 324, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell464_ok : cell464.linearCheck = true ∨ cell464.check = true :=
  Or.inl (by decide +kernel)

def cell465 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 13, 21], ![12, 36, 276, 324, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell465_ok : cell465.linearCheck = true ∨ cell465.check = true :=
  Or.inr (by decide +kernel)

def cell466 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 13, 22], ![12, 36, 276, 324, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell466_ok : cell466.linearCheck = true ∨ cell466.check = true :=
  Or.inr (by decide +kernel)

def cell467 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 13, 23], ![12, 36, 276, 324, 564], 13089970/10^8, 199571785/10^8⟩
theorem cell467_ok : cell467.linearCheck = true ∨ cell467.check = true :=
  Or.inr (by decide +kernel)

def cell468 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 16, 16], ![12, 36, 276, 396, 396], 13089970/10^8, 167087510/10^8⟩
theorem cell468_ok : cell468.linearCheck = true ∨ cell468.check = true :=
  Or.inl (by decide +kernel)

def cell469 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 20, 20], ![12, 36, 276, 492, 492], 13089970/10^8, 327987851/10^8⟩
theorem cell469_ok : cell469.linearCheck = true ∨ cell469.check = true :=
  Or.inl (by decide +kernel)

def cell470 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 20, 21], ![12, 36, 276, 492, 516], 13089970/10^8, 341135996/10^8⟩
theorem cell470_ok : cell470.linearCheck = true ∨ cell470.check = true :=
  Or.inl (by decide +kernel)

def cell471 : QuadraticCell :=
  ⟨24, ![0, 1, 11, 21, 21], ![12, 36, 276, 516, 516], 13089970/10^8, 355716842/10^8⟩
theorem cell471_ok : cell471.linearCheck = true ∨ cell471.check = true :=
  Or.inl (by decide +kernel)

def cell472 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 12, 18], ![12, 36, 300, 300, 444], 13089970/10^8, 129477102/10^8⟩
theorem cell472_ok : cell472.linearCheck = true ∨ cell472.check = true :=
  Or.inl (by decide +kernel)

def cell473 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 12, 19], ![12, 36, 300, 300, 468], 13089970/10^8, 147673507/10^8⟩
theorem cell473_ok : cell473.linearCheck = true ∨ cell473.check = true :=
  Or.inl (by decide +kernel)

def cell474 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 12, 20], ![12, 36, 300, 300, 492], 13089970/10^8, 163345605/10^8⟩
theorem cell474_ok : cell474.linearCheck = true ∨ cell474.check = true :=
  Or.inl (by decide +kernel)

def cell475 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 12, 21], ![12, 36, 300, 300, 516], 13089970/10^8, 176224596/10^8⟩
theorem cell475_ok : cell475.linearCheck = true ∨ cell475.check = true :=
  Or.inl (by decide +kernel)

def cell476 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 12, 22], ![12, 36, 300, 300, 540], 13089970/10^8, 186089750/10^8⟩
theorem cell476_ok : cell476.linearCheck = true ∨ cell476.check = true :=
  Or.inr (by decide +kernel)

def cell477 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 12, 23], ![12, 36, 300, 300, 564], 13089970/10^8, 192772057/10^8⟩
theorem cell477_ok : cell477.linearCheck = true ∨ cell477.check = true :=
  Or.inr (by decide +kernel)

def cell478 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 13, 18], ![12, 36, 300, 324, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell478_ok : cell478.linearCheck = true ∨ cell478.check = true :=
  Or.inl (by decide +kernel)

def cell479 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 13, 19], ![12, 36, 300, 324, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell479_ok : cell479.linearCheck = true ∨ cell479.check = true :=
  Or.inl (by decide +kernel)

def cell480 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 13, 20], ![12, 36, 300, 324, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell480_ok : cell480.linearCheck = true ∨ cell480.check = true :=
  Or.inl (by decide +kernel)

def cell481 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 13, 21], ![12, 36, 300, 324, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell481_ok : cell481.linearCheck = true ∨ cell481.check = true :=
  Or.inr (by decide +kernel)

def cell482 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 13, 22], ![12, 36, 300, 324, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell482_ok : cell482.linearCheck = true ∨ cell482.check = true :=
  Or.inr (by decide +kernel)

def cell483 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 13, 23], ![12, 36, 300, 324, 564], 13089970/10^8, 199571785/10^8⟩
theorem cell483_ok : cell483.linearCheck = true ∨ cell483.check = true :=
  Or.inr (by decide +kernel)

def cell484 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 18, 21], ![12, 36, 300, 444, 516], 13089970/10^8, 309711053/10^8⟩
theorem cell484_ok : cell484.linearCheck = true ∨ cell484.check = true :=
  Or.inr (by decide +kernel)

def cell485 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 19, 19], ![12, 36, 300, 468, 468], 13089970/10^8, 306243249/10^8⟩
theorem cell485_ok : cell485.linearCheck = true ∨ cell485.check = true :=
  Or.inr (by decide +kernel)

def cell486 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 19, 20], ![12, 36, 300, 468, 492], 13089970/10^8, 320626551/10^8⟩
theorem cell486_ok : cell486.linearCheck = true ∨ cell486.check = true :=
  Or.inl (by decide +kernel)

def cell487 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 19, 21], ![12, 36, 300, 468, 516], 13089970/10^8, 330633988/10^8⟩
theorem cell487_ok : cell487.linearCheck = true ∨ cell487.check = true :=
  Or.inl (by decide +kernel)

def cell488 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 20, 20], ![12, 36, 300, 492, 492], 13089970/10^8, 336423557/10^8⟩
theorem cell488_ok : cell488.linearCheck = true ∨ cell488.check = true :=
  Or.inl (by decide +kernel)

def cell489 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 20, 21], ![12, 36, 300, 492, 516], 13089970/10^8, 347871792/10^8⟩
theorem cell489_ok : cell489.linearCheck = true ∨ cell489.check = true :=
  Or.inl (by decide +kernel)

def cell490 : QuadraticCell :=
  ⟨24, ![0, 1, 12, 21, 21], ![12, 36, 300, 516, 516], 13089970/10^8, 360848617/10^8⟩
theorem cell490_ok : cell490.linearCheck = true ∨ cell490.check = true :=
  Or.inl (by decide +kernel)

def cell491 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 13, 18], ![12, 36, 324, 324, 444], 13089970/10^8, 172683800/10^8⟩
theorem cell491_ok : cell491.linearCheck = true ∨ cell491.check = true :=
  Or.inl (by decide +kernel)

def cell492 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 13, 19], ![12, 36, 324, 324, 468], 13089970/10^8, 186715933/10^8⟩
theorem cell492_ok : cell492.linearCheck = true ∨ cell492.check = true :=
  Or.inr (by decide +kernel)

def cell493 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 18, 20], ![12, 36, 324, 444, 492], 13089970/10^8, 319272858/10^8⟩
theorem cell493_ok : cell493.linearCheck = true ∨ cell493.check = true :=
  Or.inl (by decide +kernel)

def cell494 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 18, 21], ![12, 36, 324, 444, 516], 13089970/10^8, 326482403/10^8⟩
theorem cell494_ok : cell494.linearCheck = true ∨ cell494.check = true :=
  Or.inl (by decide +kernel)

def cell495 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 19, 19], ![12, 36, 324, 468, 468], 13089970/10^8, 324790696/10^8⟩
theorem cell495_ok : cell495.linearCheck = true ∨ cell495.check = true :=
  Or.inl (by decide +kernel)

def cell496 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 19, 20], ![12, 36, 324, 468, 492], 13089970/10^8, 337864902/10^8⟩
theorem cell496_ok : cell496.linearCheck = true ∨ cell496.check = true :=
  Or.inl (by decide +kernel)

def cell497 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 19, 21], ![12, 36, 324, 468, 516], 13089970/10^8, 346393789/10^8⟩
theorem cell497_ok : cell497.linearCheck = true ∨ cell497.check = true :=
  Or.inl (by decide +kernel)

def cell498 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 20, 20], ![12, 36, 324, 492, 492], 13089970/10^8, 352390912/10^8⟩
theorem cell498_ok : cell498.linearCheck = true ∨ cell498.check = true :=
  Or.inl (by decide +kernel)

def cell499 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 20, 21], ![12, 36, 324, 492, 516], 13089970/10^8, 362397358/10^8⟩
theorem cell499_ok : cell499.linearCheck = true ∨ cell499.check = true :=
  Or.inl (by decide +kernel)

def cell500 : QuadraticCell :=
  ⟨24, ![0, 1, 13, 21, 21], ![12, 36, 324, 516, 516], 13089970/10^8, 373961632/10^8⟩
theorem cell500_ok : cell500.linearCheck = true ∨ cell500.check = true :=
  Or.inl (by decide +kernel)

def cell501 : QuadraticCell :=
  ⟨24, ![0, 1, 14, 17, 22], ![12, 36, 348, 420, 540], 13089970/10^8, 326482403/10^8⟩
theorem cell501_ok : cell501.linearCheck = true ∨ cell501.check = true :=
  Or.inl (by decide +kernel)

def cell502 : QuadraticCell :=
  ⟨24, ![0, 1, 14, 17, 23], ![12, 36, 348, 420, 564], 13089970/10^8, 322179966/10^8⟩
theorem cell502_ok : cell502.linearCheck = true ∨ cell502.check = true :=
  Or.inl (by decide +kernel)

def cell503 : QuadraticCell :=
  ⟨24, ![0, 1, 15, 16, 22], ![12, 36, 372, 396, 540], 13089970/10^8, 325996469/10^8⟩
theorem cell503_ok : cell503.linearCheck = true ∨ cell503.check = true :=
  Or.inl (by decide +kernel)

def cell504 : QuadraticCell :=
  ⟨24, ![0, 1, 15, 16, 23], ![12, 36, 372, 396, 564], 13089970/10^8, 320626551/10^8⟩
theorem cell504_ok : cell504.linearCheck = true ∨ cell504.check = true :=
  Or.inl (by decide +kernel)

def cell505 : QuadraticCell :=
  ⟨24, ![0, 1, 15, 17, 22], ![12, 36, 372, 420, 540], 13089970/10^8, 351370132/10^8⟩
theorem cell505_ok : cell505.linearCheck = true ∨ cell505.check = true :=
  Or.inl (by decide +kernel)

def cell506 : QuadraticCell :=
  ⟨24, ![0, 1, 15, 17, 23], ![12, 36, 372, 420, 564], 13089970/10^8, 346393789/10^8⟩
theorem cell506_ok : cell506.linearCheck = true ∨ cell506.check = true :=
  Or.inl (by decide +kernel)

def cell507 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 6, 10], ![12, 60, 60, 156, 252], 13089970/10^8, 371208061/10^8⟩
theorem cell507_ok : cell507.linearCheck = true ∨ cell507.check = true :=
  Or.inl (by decide +kernel)

def cell508 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 6, 11], ![12, 60, 60, 156, 276], 13089970/10^8, 348336359/10^8⟩
theorem cell508_ok : cell508.linearCheck = true ∨ cell508.check = true :=
  Or.inl (by decide +kernel)

def cell509 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 7, 10], ![12, 60, 60, 180, 252], 13089970/10^8, 349386314/10^8⟩
theorem cell509_ok : cell509.linearCheck = true ∨ cell509.check = true :=
  Or.inl (by decide +kernel)

def cell510 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 7, 11], ![12, 60, 60, 180, 276], 13089970/10^8, 326029254/10^8⟩
theorem cell510_ok : cell510.linearCheck = true ∨ cell510.check = true :=
  Or.inl (by decide +kernel)

def cell511 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 8, 8], ![12, 60, 60, 204, 204], 13089970/10^8, 376634558/10^8⟩
theorem cell511_ok : cell511.linearCheck = true ∨ cell511.check = true :=
  Or.inl (by decide +kernel)

def cell512 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 8, 9], ![12, 60, 60, 204, 228], 13089970/10^8, 350692702/10^8⟩
theorem cell512_ok : cell512.linearCheck = true ∨ cell512.check = true :=
  Or.inl (by decide +kernel)

def cell513 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 8, 10], ![12, 60, 60, 204, 252], 13089970/10^8, 324886485/10^8⟩
theorem cell513_ok : cell513.linearCheck = true ∨ cell513.check = true :=
  Or.inl (by decide +kernel)

def cell514 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 8, 11], ![12, 60, 60, 204, 276], 13089970/10^8, 301229595/10^8⟩
theorem cell514_ok : cell514.linearCheck = true ∨ cell514.check = true :=
  Or.inr (by decide +kernel)

def cell515 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 9, 9], ![12, 60, 60, 228, 228], 13089970/10^8, 324777029/10^8⟩
theorem cell515_ok : cell515.linearCheck = true ∨ cell515.check = true :=
  Or.inl (by decide +kernel)

def cell516 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 11, 13], ![12, 60, 60, 276, 324], 13089970/10^8, 199147508/10^8⟩
theorem cell516_ok : cell516.linearCheck = true ∨ cell516.check = true :=
  Or.inr (by decide +kernel)

def cell517 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 11, 14], ![12, 60, 60, 276, 348], 13089970/10^8, 199316138/10^8⟩
theorem cell517_ok : cell517.linearCheck = true ∨ cell517.check = true :=
  Or.inr (by decide +kernel)

def cell518 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 11, 15], ![12, 60, 60, 276, 372], 13089970/10^8, 209327411/10^8⟩
theorem cell518_ok : cell518.linearCheck = true ∨ cell518.check = true :=
  Or.inr (by decide +kernel)

def cell519 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 12, 12], ![12, 60, 60, 300, 300], 13089970/10^8, 193039427/10^8⟩
theorem cell519_ok : cell519.linearCheck = true ∨ cell519.check = true :=
  Or.inr (by decide +kernel)

def cell520 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 12, 13], ![12, 60, 60, 300, 324], 13089970/10^8, 186063189/10^8⟩
theorem cell520_ok : cell520.linearCheck = true ∨ cell520.check = true :=
  Or.inr (by decide +kernel)

def cell521 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 12, 14], ![12, 60, 60, 300, 348], 13089970/10^8, 189386026/10^8⟩
theorem cell521_ok : cell521.linearCheck = true ∨ cell521.check = true :=
  Or.inr (by decide +kernel)

def cell522 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 12, 15], ![12, 60, 60, 300, 372], 13089970/10^8, 202291552/10^8⟩
theorem cell522_ok : cell522.linearCheck = true ∨ cell522.check = true :=
  Or.inr (by decide +kernel)

def cell523 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 13, 13], ![12, 60, 60, 324, 324], 13089970/10^8, 182586327/10^8⟩
theorem cell523_ok : cell523.linearCheck = true ∨ cell523.check = true :=
  Or.inr (by decide +kernel)

def cell524 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 13, 14], ![12, 60, 60, 324, 348], 13089970/10^8, 189477832/10^8⟩
theorem cell524_ok : cell524.linearCheck = true ∨ cell524.check = true :=
  Or.inr (by decide +kernel)

def cell525 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 13, 15], ![12, 60, 60, 324, 372], 13089970/10^8, 205273032/10^8⟩
theorem cell525_ok : cell525.linearCheck = true ∨ cell525.check = true :=
  Or.inr (by decide +kernel)

def cell526 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 14, 14], ![12, 60, 60, 348, 348], 13089970/10^8, 199571785/10^8⟩
theorem cell526_ok : cell526.linearCheck = true ∨ cell526.check = true :=
  Or.inr (by decide +kernel)

def cell527 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 14, 19], ![12, 60, 60, 348, 468], 13089970/10^8, 317285582/10^8⟩
theorem cell527_ok : cell527.linearCheck = true ∨ cell527.check = true :=
  Or.inl (by decide +kernel)

def cell528 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 15, 18], ![12, 60, 60, 372, 444], 13089970/10^8, 313053205/10^8⟩
theorem cell528_ok : cell528.linearCheck = true ∨ cell528.check = true :=
  Or.inl (by decide +kernel)

def cell529 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 15, 19], ![12, 60, 60, 372, 468], 13089970/10^8, 337234247/10^8⟩
theorem cell529_ok : cell529.linearCheck = true ∨ cell529.check = true :=
  Or.inl (by decide +kernel)

def cell530 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 16, 17], ![12, 60, 60, 396, 420], 13089970/10^8, 311699700/10^8⟩
theorem cell530_ok : cell530.linearCheck = true ∨ cell530.check = true :=
  Or.inl (by decide +kernel)

def cell531 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 16, 18], ![12, 60, 60, 396, 444], 13089970/10^8, 337402422/10^8⟩
theorem cell531_ok : cell531.linearCheck = true ∨ cell531.check = true :=
  Or.inl (by decide +kernel)

def cell532 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 16, 19], ![12, 60, 60, 396, 468], 13089970/10^8, 361287677/10^8⟩
theorem cell532_ok : cell532.linearCheck = true ∨ cell532.check = true :=
  Or.inl (by decide +kernel)

def cell533 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 17, 17], ![12, 60, 60, 420, 420], 13089970/10^8, 337730211/10^8⟩
theorem cell533_ok : cell533.linearCheck = true ∨ cell533.check = true :=
  Or.inl (by decide +kernel)

def cell534 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 17, 18], ![12, 60, 60, 420, 444], 13089970/10^8, 363403235/10^8⟩
theorem cell534_ok : cell534.linearCheck = true ∨ cell534.check = true :=
  Or.inl (by decide +kernel)

def cell535 : QuadraticCell :=
  ⟨24, ![0, 2, 2, 17, 19], ![12, 60, 60, 420, 468], 13089970/10^8, 387208816/10^8⟩
theorem cell535_ok : cell535.linearCheck = true ∨ cell535.check = true :=
  Or.inl (by decide +kernel)

def cell536 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 6, 10], ![12, 60, 84, 156, 252], 13089970/10^8, 373107873/10^8⟩
theorem cell536_ok : cell536.linearCheck = true ∨ cell536.check = true :=
  Or.inl (by decide +kernel)

def cell537 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 6, 11], ![12, 60, 84, 156, 276], 13089970/10^8, 349386314/10^8⟩
theorem cell537_ok : cell537.linearCheck = true ∨ cell537.check = true :=
  Or.inl (by decide +kernel)

def cell538 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 7, 10], ![12, 60, 84, 180, 252], 13089970/10^8, 352372446/10^8⟩
theorem cell538_ok : cell538.linearCheck = true ∨ cell538.check = true :=
  Or.inl (by decide +kernel)

def cell539 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 7, 11], ![12, 60, 84, 180, 276], 13089970/10^8, 328190699/10^8⟩
theorem cell539_ok : cell539.linearCheck = true ∨ cell539.check = true :=
  Or.inl (by decide +kernel)

def cell540 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 8, 8], ![12, 60, 84, 204, 204], 13089970/10^8, 380334928/10^8⟩
theorem cell540_ok : cell540.linearCheck = true ∨ cell540.check = true :=
  Or.inl (by decide +kernel)

def cell541 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 8, 9], ![12, 60, 84, 204, 228], 13089970/10^8, 354663839/10^8⟩
theorem cell541_ok : cell541.linearCheck = true ∨ cell541.check = true :=
  Or.inl (by decide +kernel)

def cell542 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 8, 10], ![12, 60, 84, 204, 252], 13089970/10^8, 328632825/10^8⟩
theorem cell542_ok : cell542.linearCheck = true ∨ cell542.check = true :=
  Or.inl (by decide +kernel)

def cell543 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 8, 11], ![12, 60, 84, 204, 276], 13089970/10^8, 304148141/10^8⟩
theorem cell543_ok : cell543.linearCheck = true ∨ cell543.check = true :=
  Or.inr (by decide +kernel)

def cell544 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 9, 9], ![12, 60, 84, 228, 228], 13089970/10^8, 329061068/10^8⟩
theorem cell544_ok : cell544.linearCheck = true ∨ cell544.check = true :=
  Or.inl (by decide +kernel)

def cell545 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 9, 10], ![12, 60, 84, 228, 252], 13089970/10^8, 303002981/10^8⟩
theorem cell545_ok : cell545.linearCheck = true ∨ cell545.check = true :=
  Or.inr (by decide +kernel)

def cell546 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 11, 13], ![12, 60, 84, 276, 324], 13089970/10^8, 195571419/10^8⟩
theorem cell546_ok : cell546.linearCheck = true ∨ cell546.check = true :=
  Or.inr (by decide +kernel)

def cell547 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 11, 14], ![12, 60, 84, 276, 348], 13089970/10^8, 192350846/10^8⟩
theorem cell547_ok : cell547.linearCheck = true ∨ cell547.check = true :=
  Or.inr (by decide +kernel)

def cell548 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 11, 15], ![12, 60, 84, 276, 372], 13089970/10^8, 199316138/10^8⟩
theorem cell548_ok : cell548.linearCheck = true ∨ cell548.check = true :=
  Or.inr (by decide +kernel)

def cell549 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 12, 12], ![12, 60, 84, 300, 300], 13089970/10^8, 189919118/10^8⟩
theorem cell549_ok : cell549.linearCheck = true ∨ cell549.check = true :=
  Or.inr (by decide +kernel)

def cell550 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 12, 13], ![12, 60, 84, 300, 324], 13089970/10^8, 179566692/10^8⟩
theorem cell550_ok : cell550.linearCheck = true ∨ cell550.check = true :=
  Or.inr (by decide +kernel)

def cell551 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 12, 14], ![12, 60, 84, 300, 348], 13089970/10^8, 179374549/10^8⟩
theorem cell551_ok : cell551.linearCheck = true ∨ cell551.check = true :=
  Or.inl (by decide +kernel)

def cell552 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 12, 15], ![12, 60, 84, 300, 372], 13089970/10^8, 189386026/10^8⟩
theorem cell552_ok : cell552.linearCheck = true ∨ cell552.check = true :=
  Or.inr (by decide +kernel)

def cell553 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 13, 13], ![12, 60, 84, 324, 324], 13089970/10^8, 172574881/10^8⟩
theorem cell553_ok : cell553.linearCheck = true ∨ cell553.check = true :=
  Or.inl (by decide +kernel)

def cell554 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 13, 14], ![12, 60, 84, 324, 348], 13089970/10^8, 176152339/10^8⟩
theorem cell554_ok : cell554.linearCheck = true ∨ cell554.check = true :=
  Or.inl (by decide +kernel)

def cell555 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 13, 15], ![12, 60, 84, 324, 372], 13089970/10^8, 189477832/10^8⟩
theorem cell555_ok : cell555.linearCheck = true ∨ cell555.check = true :=
  Or.inr (by decide +kernel)

def cell556 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 14, 14], ![12, 60, 84, 348, 348], 13089970/10^8, 183412568/10^8⟩
theorem cell556_ok : cell556.linearCheck = true ∨ cell556.check = true :=
  Or.inr (by decide +kernel)

def cell557 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 14, 15], ![12, 60, 84, 348, 372], 13089970/10^8, 199571785/10^8⟩
theorem cell557_ok : cell557.linearCheck = true ∨ cell557.check = true :=
  Or.inr (by decide +kernel)

def cell558 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 15, 19], ![12, 60, 84, 372, 468], 13089970/10^8, 317285582/10^8⟩
theorem cell558_ok : cell558.linearCheck = true ∨ cell558.check = true :=
  Or.inl (by decide +kernel)

def cell559 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 16, 18], ![12, 60, 84, 396, 444], 13089970/10^8, 316462567/10^8⟩
theorem cell559_ok : cell559.linearCheck = true ∨ cell559.check = true :=
  Or.inl (by decide +kernel)

def cell560 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 16, 19], ![12, 60, 84, 396, 468], 13089970/10^8, 340815880/10^8⟩
theorem cell560_ok : cell560.linearCheck = true ∨ cell560.check = true :=
  Or.inl (by decide +kernel)

def cell561 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 17, 17], ![12, 60, 84, 420, 420], 13089970/10^8, 316469993/10^8⟩
theorem cell561_ok : cell561.linearCheck = true ∨ cell561.check = true :=
  Or.inl (by decide +kernel)

def cell562 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 17, 18], ![12, 60, 84, 420, 444], 13089970/10^8, 342329825/10^8⟩
theorem cell562_ok : cell562.linearCheck = true ∨ cell562.check = true :=
  Or.inl (by decide +kernel)

def cell563 : QuadraticCell :=
  ⟨24, ![0, 2, 3, 17, 19], ![12, 60, 84, 420, 468], 13089970/10^8, 366574660/10^8⟩
theorem cell563_ok : cell563.linearCheck = true ∨ cell563.check = true :=
  Or.inl (by decide +kernel)

def cell564 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 4, 16], ![12, 60, 108, 108, 396], 13089970/10^8, 357757807/10^8⟩
theorem cell564_ok : cell564.linearCheck = true ∨ cell564.check = true :=
  Or.inl (by decide +kernel)

def cell565 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 4, 17], ![12, 60, 108, 108, 420], 13089970/10^8, 377357592/10^8⟩
theorem cell565_ok : cell565.linearCheck = true ∨ cell565.check = true :=
  Or.inl (by decide +kernel)

def cell566 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 5, 16], ![12, 60, 108, 132, 396], 13089970/10^8, 339036152/10^8⟩
theorem cell566_ok : cell566.linearCheck = true ∨ cell566.check = true :=
  Or.inl (by decide +kernel)

def cell567 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 5, 17], ![12, 60, 108, 132, 420], 13089970/10^8, 357757807/10^8⟩
theorem cell567_ok : cell567.linearCheck = true ∨ cell567.check = true :=
  Or.inl (by decide +kernel)

def cell568 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 6, 10], ![12, 60, 108, 156, 252], 13089970/10^8, 370003425/10^8⟩
theorem cell568_ok : cell568.linearCheck = true ∨ cell568.check = true :=
  Or.inl (by decide +kernel)

def cell569 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 6, 11], ![12, 60, 108, 156, 276], 13089970/10^8, 345559088/10^8⟩
theorem cell569_ok : cell569.linearCheck = true ∨ cell569.check = true :=
  Or.inl (by decide +kernel)

def cell570 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 6, 18], ![12, 60, 108, 156, 444], 13089970/10^8, 357757807/10^8⟩
theorem cell570_ok : cell570.linearCheck = true ∨ cell570.check = true :=
  Or.inl (by decide +kernel)

def cell571 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 6, 19], ![12, 60, 108, 156, 468], 13089970/10^8, 383267073/10^8⟩
theorem cell571_ok : cell571.linearCheck = true ∨ cell571.check = true :=
  Or.inl (by decide +kernel)

def cell572 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 7, 10], ![12, 60, 108, 180, 252], 13089970/10^8, 350461342/10^8⟩
theorem cell572_ok : cell572.linearCheck = true ∨ cell572.check = true :=
  Or.inl (by decide +kernel)

def cell573 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 7, 11], ![12, 60, 108, 180, 276], 13089970/10^8, 325596661/10^8⟩
theorem cell573_ok : cell573.linearCheck = true ∨ cell573.check = true :=
  Or.inl (by decide +kernel)

def cell574 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 7, 18], ![12, 60, 108, 180, 444], 13089970/10^8, 332341112/10^8⟩
theorem cell574_ok : cell574.linearCheck = true ∨ cell574.check = true :=
  Or.inl (by decide +kernel)

def cell575 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 7, 19], ![12, 60, 108, 180, 468], 13089970/10^8, 357757807/10^8⟩
theorem cell575_ok : cell575.linearCheck = true ∨ cell575.check = true :=
  Or.inl (by decide +kernel)

def cell576 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 8], ![12, 60, 108, 204, 204], 13089970/10^8, 378998933/10^8⟩
theorem cell576_ok : cell576.linearCheck = true ∨ cell576.check = true :=
  Or.inl (by decide +kernel)

def cell577 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 9], ![12, 60, 108, 204, 228], 13089970/10^8, 353729748/10^8⟩
theorem cell577_ok : cell577.linearCheck = true ∨ cell577.check = true :=
  Or.inl (by decide +kernel)

def cell578 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 10], ![12, 60, 108, 204, 252], 13089970/10^8, 327624525/10^8⟩
theorem cell578_ok : cell578.linearCheck = true ∨ cell578.check = true :=
  Or.inl (by decide +kernel)

def cell579 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 18], ![12, 60, 108, 204, 444], 13089970/10^8, 306243249/10^8⟩
theorem cell579_ok : cell579.linearCheck = true ∨ cell579.check = true :=
  Or.inr (by decide +kernel)

def cell580 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 19], ![12, 60, 108, 204, 468], 13089970/10^8, 331675197/10^8⟩
theorem cell580_ok : cell580.linearCheck = true ∨ cell580.check = true :=
  Or.inl (by decide +kernel)

def cell581 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 20], ![12, 60, 108, 204, 492], 13089970/10^8, 357757807/10^8⟩
theorem cell581_ok : cell581.linearCheck = true ∨ cell581.check = true :=
  Or.inl (by decide +kernel)

def cell582 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 8, 21], ![12, 60, 108, 204, 516], 13089970/10^8, 382761161/10^8⟩
theorem cell582_ok : cell582.linearCheck = true ∨ cell582.check = true :=
  Or.inl (by decide +kernel)

def cell583 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 9, 9], ![12, 60, 108, 228, 228], 13089970/10^8, 328591303/10^8⟩
theorem cell583_ok : cell583.linearCheck = true ∨ cell583.check = true :=
  Or.inl (by decide +kernel)

def cell584 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 9, 19], ![12, 60, 108, 228, 468], 13089970/10^8, 306875335/10^8⟩
theorem cell584_ok : cell584.linearCheck = true ∨ cell584.check = true :=
  Or.inr (by decide +kernel)

def cell585 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 9, 20], ![12, 60, 108, 228, 492], 13089970/10^8, 332923653/10^8⟩
theorem cell585_ok : cell585.linearCheck = true ∨ cell585.check = true :=
  Or.inl (by decide +kernel)

def cell586 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 9, 21], ![12, 60, 108, 228, 516], 13089970/10^8, 357757807/10^8⟩
theorem cell586_ok : cell586.linearCheck = true ∨ cell586.check = true :=
  Or.inl (by decide +kernel)

def cell587 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 10, 14], ![12, 60, 108, 252, 348], 13089970/10^8, 204167743/10^8⟩
theorem cell587_ok : cell587.linearCheck = true ∨ cell587.check = true :=
  Or.inr (by decide +kernel)

def cell588 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 10, 15], ![12, 60, 108, 252, 372], 13089970/10^8, 205947891/10^8⟩
theorem cell588_ok : cell588.linearCheck = true ∨ cell588.check = true :=
  Or.inr (by decide +kernel)

def cell589 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 11, 13], ![12, 60, 108, 276, 324], 13089970/10^8, 188649059/10^8⟩
theorem cell589_ok : cell589.linearCheck = true ∨ cell589.check = true :=
  Or.inr (by decide +kernel)

def cell590 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 11, 14], ![12, 60, 108, 276, 348], 13089970/10^8, 182095500/10^8⟩
theorem cell590_ok : cell590.linearCheck = true ∨ cell590.check = true :=
  Or.inr (by decide +kernel)

def cell591 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 11, 15], ![12, 60, 108, 276, 372], 13089970/10^8, 185930958/10^8⟩
theorem cell591_ok : cell591.linearCheck = true ∨ cell591.check = true :=
  Or.inr (by decide +kernel)

def cell592 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 12, 12], ![12, 60, 108, 300, 300], 13089970/10^8, 183553367/10^8⟩
theorem cell592_ok : cell592.linearCheck = true ∨ cell592.check = true :=
  Or.inr (by decide +kernel)

def cell593 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 12, 13], ![12, 60, 108, 300, 324], 13089970/10^8, 170008826/10^8⟩
theorem cell593_ok : cell593.linearCheck = true ∨ cell593.check = true :=
  Or.inl (by decide +kernel)

def cell594 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 12, 14], ![12, 60, 108, 300, 348], 13089970/10^8, 166293923/10^8⟩
theorem cell594_ok : cell594.linearCheck = true ∨ cell594.check = true :=
  Or.inl (by decide +kernel)

def cell595 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 12, 15], ![12, 60, 108, 300, 372], 13089970/10^8, 173288724/10^8⟩
theorem cell595_ok : cell595.linearCheck = true ∨ cell595.check = true :=
  Or.inl (by decide +kernel)

def cell596 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 12, 16], ![12, 60, 108, 300, 396], 13089970/10^8, 189386026/10^8⟩
theorem cell596_ok : cell596.linearCheck = true ∨ cell596.check = true :=
  Or.inr (by decide +kernel)

def cell597 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 13, 13], ![12, 60, 108, 324, 324], 13089970/10^8, 159615571/10^8⟩
theorem cell597_ok : cell597.linearCheck = true ∨ cell597.check = true :=
  Or.inl (by decide +kernel)

def cell598 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 13, 14], ![12, 60, 108, 324, 348], 13089970/10^8, 159825915/10^8⟩
theorem cell598_ok : cell598.linearCheck = true ∨ cell598.check = true :=
  Or.inl (by decide +kernel)

def cell599 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 13, 15], ![12, 60, 108, 324, 372], 13089970/10^8, 170587222/10^8⟩
theorem cell599_ok : cell599.linearCheck = true ∨ cell599.check = true :=
  Or.inl (by decide +kernel)

def cell600 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 13, 16], ![12, 60, 108, 324, 396], 13089970/10^8, 189477832/10^8⟩
theorem cell600_ok : cell600.linearCheck = true ∨ cell600.check = true :=
  Or.inr (by decide +kernel)

def cell601 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 14, 14], ![12, 60, 108, 348, 348], 13089970/10^8, 164239103/10^8⟩
theorem cell601_ok : cell601.linearCheck = true ∨ cell601.check = true :=
  Or.inl (by decide +kernel)

def cell602 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 14, 15], ![12, 60, 108, 348, 372], 13089970/10^8, 178456396/10^8⟩
theorem cell602_ok : cell602.linearCheck = true ∨ cell602.check = true :=
  Or.inl (by decide +kernel)

def cell603 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 15, 15], ![12, 60, 108, 372, 372], 13089970/10^8, 195145726/10^8⟩
theorem cell603_ok : cell603.linearCheck = true ∨ cell603.check = true :=
  Or.inr (by decide +kernel)

def cell604 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 16, 19], ![12, 60, 108, 396, 468], 13089970/10^8, 317285582/10^8⟩
theorem cell604_ok : cell604.linearCheck = true ∨ cell604.check = true :=
  Or.inl (by decide +kernel)

def cell605 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 16, 20], ![12, 60, 108, 396, 492], 13089970/10^8, 339399029/10^8⟩
theorem cell605_ok : cell605.linearCheck = true ∨ cell605.check = true :=
  Or.inl (by decide +kernel)

def cell606 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 16, 21], ![12, 60, 108, 396, 516], 13089970/10^8, 358053146/10^8⟩
theorem cell606_ok : cell606.linearCheck = true ∨ cell606.check = true :=
  Or.inl (by decide +kernel)

def cell607 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 17, 18], ![12, 60, 108, 420, 444], 13089970/10^8, 318357699/10^8⟩
theorem cell607_ok : cell607.linearCheck = true ∨ cell607.check = true :=
  Or.inl (by decide +kernel)

def cell608 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 17, 19], ![12, 60, 108, 420, 468], 13089970/10^8, 342892305/10^8⟩
theorem cell608_ok : cell608.linearCheck = true ∨ cell608.check = true :=
  Or.inl (by decide +kernel)

def cell609 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 17, 20], ![12, 60, 108, 420, 492], 13089970/10^8, 364774528/10^8⟩
theorem cell609_ok : cell609.linearCheck = true ∨ cell609.check = true :=
  Or.inl (by decide +kernel)

def cell610 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 17, 21], ![12, 60, 108, 420, 516], 13089970/10^8, 383082621/10^8⟩
theorem cell610_ok : cell610.linearCheck = true ∨ cell610.check = true :=
  Or.inl (by decide +kernel)

def cell611 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 18, 18], ![12, 60, 108, 444, 444], 13089970/10^8, 344340936/10^8⟩
theorem cell611_ok : cell611.linearCheck = true ∨ cell611.check = true :=
  Or.inl (by decide +kernel)

def cell612 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 18, 19], ![12, 60, 108, 444, 468], 13089970/10^8, 368931855/10^8⟩
theorem cell612_ok : cell612.linearCheck = true ∨ cell612.check = true :=
  Or.inl (by decide +kernel)

def cell613 : QuadraticCell :=
  ⟨24, ![0, 2, 4, 19, 19], ![12, 60, 108, 468, 468], 13089970/10^8, 393717811/10^8⟩
theorem cell613_ok : cell613.linearCheck = true ∨ cell613.check = true :=
  Or.inl (by decide +kernel)

def cell614 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 5, 16], ![12, 60, 132, 132, 396], 13089970/10^8, 321346142/10^8⟩
theorem cell614_ok : cell614.linearCheck = true ∨ cell614.check = true :=
  Or.inl (by decide +kernel)

def cell615 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 5, 17], ![12, 60, 132, 132, 420], 13089970/10^8, 339036152/10^8⟩
theorem cell615_ok : cell615.linearCheck = true ∨ cell615.check = true :=
  Or.inl (by decide +kernel)

def cell616 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 6, 10], ![12, 60, 132, 156, 252], 13089970/10^8, 361983131/10^8⟩
theorem cell616_ok : cell616.linearCheck = true ∨ cell616.check = true :=
  Or.inl (by decide +kernel)

def cell617 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 6, 11], ![12, 60, 132, 156, 276], 13089970/10^8, 336957470/10^8⟩
theorem cell617_ok : cell617.linearCheck = true ∨ cell617.check = true :=
  Or.inl (by decide +kernel)

def cell618 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 6, 18], ![12, 60, 132, 156, 444], 13089970/10^8, 339036152/10^8⟩
theorem cell618_ok : cell618.linearCheck = true ∨ cell618.check = true :=
  Or.inl (by decide +kernel)

def cell619 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 6, 19], ![12, 60, 132, 156, 468], 13089970/10^8, 364236392/10^8⟩
theorem cell619_ok : cell619.linearCheck = true ∨ cell619.check = true :=
  Or.inl (by decide +kernel)

def cell620 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 7, 10], ![12, 60, 132, 180, 252], 13089970/10^8, 343704480/10^8⟩
theorem cell620_ok : cell620.linearCheck = true ∨ cell620.check = true :=
  Or.inl (by decide +kernel)

def cell621 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 7, 11], ![12, 60, 132, 180, 276], 13089970/10^8, 318312429/10^8⟩
theorem cell621_ok : cell621.linearCheck = true ∨ cell621.check = true :=
  Or.inl (by decide +kernel)

def cell622 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 7, 18], ![12, 60, 132, 180, 444], 13089970/10^8, 313983826/10^8⟩
theorem cell622_ok : cell622.linearCheck = true ∨ cell622.check = true :=
  Or.inl (by decide +kernel)

def cell623 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 7, 19], ![12, 60, 132, 180, 468], 13089970/10^8, 339036152/10^8⟩
theorem cell623_ok : cell623.linearCheck = true ∨ cell623.check = true :=
  Or.inl (by decide +kernel)

def cell624 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 8, 8], ![12, 60, 132, 204, 204], 13089970/10^8, 372665167/10^8⟩
theorem cell624_ok : cell624.linearCheck = true ∨ cell624.check = true :=
  Or.inl (by decide +kernel)

def cell625 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 8, 9], ![12, 60, 132, 204, 228], 13089970/10^8, 347915727/10^8⟩
theorem cell625_ok : cell625.linearCheck = true ∨ cell625.check = true :=
  Or.inl (by decide +kernel)

def cell626 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 8, 10], ![12, 60, 132, 204, 252], 13089970/10^8, 321886952/10^8⟩
theorem cell626_ok : cell626.linearCheck = true ∨ cell626.check = true :=
  Or.inl (by decide +kernel)

def cell627 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 8, 19], ![12, 60, 132, 204, 468], 13089970/10^8, 312933002/10^8⟩
theorem cell627_ok : cell627.linearCheck = true ∨ cell627.check = true :=
  Or.inl (by decide +kernel)

def cell628 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 8, 20], ![12, 60, 132, 204, 492], 13089970/10^8, 339036152/10^8⟩
theorem cell628_ok : cell628.linearCheck = true ∨ cell628.check = true :=
  Or.inl (by decide +kernel)

def cell629 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 8, 21], ![12, 60, 132, 204, 516], 13089970/10^8, 364389196/10^8⟩
theorem cell629_ok : cell629.linearCheck = true ∨ cell629.check = true :=
  Or.inl (by decide +kernel)

def cell630 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 9, 9], ![12, 60, 132, 228, 228], 13089970/10^8, 323379570/10^8⟩
theorem cell630_ok : cell630.linearCheck = true ∨ cell630.check = true :=
  Or.inl (by decide +kernel)

def cell631 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 9, 20], ![12, 60, 132, 228, 492], 13089970/10^8, 313806478/10^8⟩
theorem cell631_ok : cell631.linearCheck = true ∨ cell631.check = true :=
  Or.inl (by decide +kernel)

def cell632 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 9, 21], ![12, 60, 132, 228, 516], 13089970/10^8, 339036152/10^8⟩
theorem cell632_ok : cell632.linearCheck = true ∨ cell632.check = true :=
  Or.inl (by decide +kernel)

def cell633 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 10, 14], ![12, 60, 132, 252, 348], 13089970/10^8, 192338462/10^8⟩
theorem cell633_ok : cell633.linearCheck = true ∨ cell633.check = true :=
  Or.inr (by decide +kernel)

def cell634 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 10, 15], ![12, 60, 132, 252, 372], 13089970/10^8, 191164293/10^8⟩
theorem cell634_ok : cell634.linearCheck = true ∨ cell634.check = true :=
  Or.inr (by decide +kernel)

def cell635 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 11, 13], ![12, 60, 132, 276, 324], 13089970/10^8, 178498873/10^8⟩
theorem cell635_ok : cell635.linearCheck = true ∨ cell635.check = true :=
  Or.inl (by decide +kernel)

def cell636 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 11, 14], ![12, 60, 132, 276, 348], 13089970/10^8, 168725778/10^8⟩
theorem cell636_ok : cell636.linearCheck = true ∨ cell636.check = true :=
  Or.inl (by decide +kernel)

def cell637 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 11, 15], ![12, 60, 132, 276, 372], 13089970/10^8, 169409487/10^8⟩
theorem cell637_ok : cell637.linearCheck = true ∨ cell637.check = true :=
  Or.inl (by decide +kernel)

def cell638 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 12, 12], ![12, 60, 132, 300, 300], 13089970/10^8, 174051545/10^8⟩
theorem cell638_ok : cell638.linearCheck = true ∨ cell638.check = true :=
  Or.inl (by decide +kernel)

def cell639 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 12, 13], ![12, 60, 132, 300, 324], 13089970/10^8, 157555131/10^8⟩
theorem cell639_ok : cell639.linearCheck = true ∨ cell639.check = true :=
  Or.inl (by decide +kernel)

def cell640 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 12, 14], ![12, 60, 132, 300, 348], 13089970/10^8, 150367962/10^8⟩
theorem cell640_ok : cell640.linearCheck = true ∨ cell640.check = true :=
  Or.inl (by decide +kernel)

def cell641 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 12, 15], ![12, 60, 132, 300, 372], 13089970/10^8, 154290224/10^8⟩
theorem cell641_ok : cell641.linearCheck = true ∨ cell641.check = true :=
  Or.inl (by decide +kernel)

def cell642 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 12, 16], ![12, 60, 132, 300, 396], 13089970/10^8, 168306367/10^8⟩
theorem cell642_ok : cell642.linearCheck = true ∨ cell642.check = true :=
  Or.inl (by decide +kernel)

def cell643 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 12, 17], ![12, 60, 132, 300, 420], 13089970/10^8, 189386026/10^8⟩
theorem cell643_ok : cell643.linearCheck = true ∨ cell643.check = true :=
  Or.inr (by decide +kernel)

def cell644 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 13, 13], ![12, 60, 132, 324, 324], 13089970/10^8, 143931460/10^8⟩
theorem cell644_ok : cell644.linearCheck = true ∨ cell644.check = true :=
  Or.inl (by decide +kernel)

def cell645 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 13, 14], ![12, 60, 132, 324, 348], 13089970/10^8, 140782438/10^8⟩
theorem cell645_ok : cell645.linearCheck = true ∨ cell645.check = true :=
  Or.inl (by decide +kernel)

def cell646 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 13, 15], ![12, 60, 132, 324, 372], 13089970/10^8, 148979892/10^8⟩
theorem cell646_ok : cell646.linearCheck = true ∨ cell646.check = true :=
  Or.inl (by decide +kernel)

def cell647 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 13, 16], ![12, 60, 132, 324, 396], 13089970/10^8, 166374071/10^8⟩
theorem cell647_ok : cell647.linearCheck = true ∨ cell647.check = true :=
  Or.inl (by decide +kernel)

def cell648 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 13, 17], ![12, 60, 132, 324, 420], 13089970/10^8, 189477832/10^8⟩
theorem cell648_ok : cell648.linearCheck = true ∨ cell648.check = true :=
  Or.inr (by decide +kernel)

def cell649 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 14, 14], ![12, 60, 132, 348, 348], 13089970/10^8, 142429251/10^8⟩
theorem cell649_ok : cell649.linearCheck = true ∨ cell649.check = true :=
  Or.inl (by decide +kernel)

def cell650 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 14, 15], ![12, 60, 132, 348, 372], 13089970/10^8, 154848086/10^8⟩
theorem cell650_ok : cell650.linearCheck = true ∨ cell650.check = true :=
  Or.inl (by decide +kernel)

def cell651 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 14, 16], ![12, 60, 132, 348, 396], 13089970/10^8, 175053183/10^8⟩
theorem cell651_ok : cell651.linearCheck = true ∨ cell651.check = true :=
  Or.inl (by decide +kernel)

def cell652 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 15, 15], ![12, 60, 132, 372, 372], 13089970/10^8, 170389949/10^8⟩
theorem cell652_ok : cell652.linearCheck = true ∨ cell652.check = true :=
  Or.inl (by decide +kernel)

def cell653 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 16, 20], ![12, 60, 132, 396, 492], 13089970/10^8, 314143140/10^8⟩
theorem cell653_ok : cell653.linearCheck = true ∨ cell653.check = true :=
  Or.inl (by decide +kernel)

def cell654 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 16, 21], ![12, 60, 132, 396, 516], 13089970/10^8, 333188811/10^8⟩
theorem cell654_ok : cell654.linearCheck = true ∨ cell654.check = true :=
  Or.inl (by decide +kernel)

def cell655 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 17, 19], ![12, 60, 132, 420, 468], 13089970/10^8, 317285582/10^8⟩
theorem cell655_ok : cell655.linearCheck = true ∨ cell655.check = true :=
  Or.inl (by decide +kernel)

def cell656 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 17, 20], ![12, 60, 132, 420, 492], 13089970/10^8, 339399029/10^8⟩
theorem cell656_ok : cell656.linearCheck = true ∨ cell656.check = true :=
  Or.inl (by decide +kernel)

def cell657 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 17, 21], ![12, 60, 132, 420, 516], 13089970/10^8, 358053146/10^8⟩
theorem cell657_ok : cell657.linearCheck = true ∨ cell657.check = true :=
  Or.inl (by decide +kernel)

def cell658 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 18, 18], ![12, 60, 132, 444, 444], 13089970/10^8, 318636983/10^8⟩
theorem cell658_ok : cell658.linearCheck = true ∨ cell658.check = true :=
  Or.inl (by decide +kernel)

def cell659 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 18, 19], ![12, 60, 132, 444, 468], 13089970/10^8, 343349962/10^8⟩
theorem cell659_ok : cell659.linearCheck = true ∨ cell659.check = true :=
  Or.inl (by decide +kernel)

def cell660 : QuadraticCell :=
  ⟨24, ![0, 2, 5, 19, 19], ![12, 60, 132, 468, 468], 13089970/10^8, 368255120/10^8⟩
theorem cell660_ok : cell660.linearCheck = true ∨ cell660.check = true :=
  Or.inl (by decide +kernel)

def cell661 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 6, 10], ![12, 60, 156, 156, 252], 13089970/10^8, 349281156/10^8⟩
theorem cell661_ok : cell661.linearCheck = true ∨ cell661.check = true :=
  Or.inl (by decide +kernel)

def cell662 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 6, 11], ![12, 60, 156, 156, 276], 13089970/10^8, 323818834/10^8⟩
theorem cell662_ok : cell662.linearCheck = true ∨ cell662.check = true :=
  Or.inl (by decide +kernel)

def cell663 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 6, 18], ![12, 60, 156, 156, 444], 13089970/10^8, 316868977/10^8⟩
theorem cell663_ok : cell663.linearCheck = true ∨ cell663.check = true :=
  Or.inl (by decide +kernel)

def cell664 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 6, 19], ![12, 60, 156, 156, 468], 13089970/10^8, 341777794/10^8⟩
theorem cell664_ok : cell664.linearCheck = true ∨ cell664.check = true :=
  Or.inl (by decide +kernel)

def cell665 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 6, 20], ![12, 60, 156, 156, 492], 13089970/10^8, 367871767/10^8⟩
theorem cell665_ok : cell665.linearCheck = true ∨ cell665.check = true :=
  Or.inl (by decide +kernel)

def cell666 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 6, 21], ![12, 60, 156, 156, 516], 13089970/10^8, 393315061/10^8⟩
theorem cell666_ok : cell666.linearCheck = true ∨ cell666.check = true :=
  Or.inl (by decide +kernel)

def cell667 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 7, 10], ![12, 60, 156, 180, 252], 13089970/10^8, 332287275/10^8⟩
theorem cell667_ok : cell667.linearCheck = true ∨ cell667.check = true :=
  Or.inl (by decide +kernel)

def cell668 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 7, 19], ![12, 60, 156, 180, 468], 13089970/10^8, 316868977/10^8⟩
theorem cell668_ok : cell668.linearCheck = true ∨ cell668.check = true :=
  Or.inl (by decide +kernel)

def cell669 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 7, 20], ![12, 60, 156, 180, 492], 13089970/10^8, 342938771/10^8⟩
theorem cell669_ok : cell669.linearCheck = true ∨ cell669.check = true :=
  Or.inl (by decide +kernel)

def cell670 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 7, 21], ![12, 60, 156, 180, 516], 13089970/10^8, 368502016/10^8⟩
theorem cell670_ok : cell670.linearCheck = true ∨ cell670.check = true :=
  Or.inl (by decide +kernel)

def cell671 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 8, 20], ![12, 60, 156, 204, 492], 13089970/10^8, 316868977/10^8⟩
theorem cell671_ok : cell671.linearCheck = true ∨ cell671.check = true :=
  Or.inl (by decide +kernel)

def cell672 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 8, 21], ![12, 60, 156, 204, 516], 13089970/10^8, 342456069/10^8⟩
theorem cell672_ok : cell672.linearCheck = true ∨ cell672.check = true :=
  Or.inl (by decide +kernel)

def cell673 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 8, 22], ![12, 60, 156, 204, 540], 13089970/10^8, 366099465/10^8⟩
theorem cell673_ok : cell673.linearCheck = true ∨ cell673.check = true :=
  Or.inl (by decide +kernel)

def cell674 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 8, 23], ![12, 60, 156, 204, 564], 13089970/10^8, 386681084/10^8⟩
theorem cell674_ok : cell674.linearCheck = true ∨ cell674.check = true :=
  Or.inl (by decide +kernel)

def cell675 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 9, 15], ![12, 60, 156, 228, 372], 13089970/10^8, 198958499/10^8⟩
theorem cell675_ok : cell675.linearCheck = true ∨ cell675.check = true :=
  Or.inr (by decide +kernel)

def cell676 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 9, 21], ![12, 60, 156, 228, 516], 13089970/10^8, 316868977/10^8⟩
theorem cell676_ok : cell676.linearCheck = true ∨ cell676.check = true :=
  Or.inl (by decide +kernel)

def cell677 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 9, 22], ![12, 60, 156, 228, 540], 13089970/10^8, 340355818/10^8⟩
theorem cell677_ok : cell677.linearCheck = true ∨ cell677.check = true :=
  Or.inl (by decide +kernel)

def cell678 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 9, 23], ![12, 60, 156, 228, 564], 13089970/10^8, 360770233/10^8⟩
theorem cell678_ok : cell678.linearCheck = true ∨ cell678.check = true :=
  Or.inl (by decide +kernel)

def cell679 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 10, 13], ![12, 60, 156, 252, 324], 13089970/10^8, 190942349/10^8⟩
theorem cell679_ok : cell679.linearCheck = true ∨ cell679.check = true :=
  Or.inr (by decide +kernel)

def cell680 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 10, 14], ![12, 60, 156, 252, 348], 13089970/10^8, 177257651/10^8⟩
theorem cell680_ok : cell680.linearCheck = true ∨ cell680.check = true :=
  Or.inl (by decide +kernel)

def cell681 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 10, 15], ![12, 60, 156, 252, 372], 13089970/10^8, 173223019/10^8⟩
theorem cell681_ok : cell681.linearCheck = true ∨ cell681.check = true :=
  Or.inl (by decide +kernel)

def cell682 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 10, 16], ![12, 60, 156, 252, 396], 13089970/10^8, 179758630/10^8⟩
theorem cell682_ok : cell682.linearCheck = true ∨ cell682.check = true :=
  Or.inr (by decide +kernel)

def cell683 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 10, 17], ![12, 60, 156, 252, 420], 13089970/10^8, 195407042/10^8⟩
theorem cell683_ok : cell683.linearCheck = true ∨ cell683.check = true :=
  Or.inr (by decide +kernel)

def cell684 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 11, 12], ![12, 60, 156, 276, 300], 13089970/10^8, 185639142/10^8⟩
theorem cell684_ok : cell684.linearCheck = true ∨ cell684.check = true :=
  Or.inr (by decide +kernel)

def cell685 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 11, 13], ![12, 60, 156, 276, 324], 13089970/10^8, 165294535/10^8⟩
theorem cell685_ok : cell685.linearCheck = true ∨ cell685.check = true :=
  Or.inl (by decide +kernel)

def cell686 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 11, 14], ![12, 60, 156, 276, 348], 13089970/10^8, 152470786/10^8⟩
theorem cell686_ok : cell686.linearCheck = true ∨ cell686.check = true :=
  Or.inl (by decide +kernel)

def cell687 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 11, 15], ![12, 60, 156, 276, 372], 13089970/10^8, 150049204/10^8⟩
theorem cell687_ok : cell687.linearCheck = true ∨ cell687.check = true :=
  Or.inl (by decide +kernel)

def cell688 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 11, 16], ![12, 60, 156, 276, 396], 13089970/10^8, 158664666/10^8⟩
theorem cell688_ok : cell688.linearCheck = true ∨ cell688.check = true :=
  Or.inl (by decide +kernel)

def cell689 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 11, 17], ![12, 60, 156, 276, 420], 13089970/10^8, 176196547/10^8⟩
theorem cell689_ok : cell689.linearCheck = true ∨ cell689.check = true :=
  Or.inl (by decide +kernel)

def cell690 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 12, 12], ![12, 60, 156, 300, 300], 13089970/10^8, 161577034/10^8⟩
theorem cell690_ok : cell690.linearCheck = true ∨ cell690.check = true :=
  Or.inl (by decide +kernel)

def cell691 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 12, 13], ![12, 60, 156, 300, 324], 13089970/10^8, 142422102/10^8⟩
theorem cell691_ok : cell691.linearCheck = true ∨ cell691.check = true :=
  Or.inl (by decide +kernel)

def cell692 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 13, 13], ![12, 60, 156, 324, 324], 13089970/10^8, 125793240/10^8⟩
theorem cell692_ok : cell692.linearCheck = true ∨ cell692.check = true :=
  Or.inl (by decide +kernel)

def cell693 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 14, 16], ![12, 60, 156, 348, 396], 13089970/10^8, 149144886/10^8⟩
theorem cell693_ok : cell693.linearCheck = true ∨ cell693.check = true :=
  Or.inl (by decide +kernel)

def cell694 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 14, 17], ![12, 60, 156, 348, 420], 13089970/10^8, 173530840/10^8⟩
theorem cell694_ok : cell694.linearCheck = true ∨ cell694.check = true :=
  Or.inl (by decide +kernel)

def cell695 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 15, 16], ![12, 60, 156, 372, 396], 13089970/10^8, 166288195/10^8⟩
theorem cell695_ok : cell695.linearCheck = true ∨ cell695.check = true :=
  Or.inl (by decide +kernel)

def cell696 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 16, 21], ![12, 60, 156, 396, 516], 13089970/10^8, 307133672/10^8⟩
theorem cell696_ok : cell696.linearCheck = true ∨ cell696.check = true :=
  Or.inr (by decide +kernel)

def cell697 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 17, 20], ![12, 60, 156, 420, 492], 13089970/10^8, 313297380/10^8⟩
theorem cell697_ok : cell697.linearCheck = true ∨ cell697.check = true :=
  Or.inl (by decide +kernel)

def cell698 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 17, 21], ![12, 60, 156, 420, 516], 13089970/10^8, 331966624/10^8⟩
theorem cell698_ok : cell698.linearCheck = true ∨ cell698.check = true :=
  Or.inl (by decide +kernel)

def cell699 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 18, 19], ![12, 60, 156, 444, 468], 13089970/10^8, 317285582/10^8⟩
theorem cell699_ok : cell699.linearCheck = true ∨ cell699.check = true :=
  Or.inl (by decide +kernel)

def cell700 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 18, 20], ![12, 60, 156, 444, 492], 13089970/10^8, 339399029/10^8⟩
theorem cell700_ok : cell700.linearCheck = true ∨ cell700.check = true :=
  Or.inl (by decide +kernel)

def cell701 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 18, 21], ![12, 60, 156, 444, 516], 13089970/10^8, 358053146/10^8⟩
theorem cell701_ok : cell701.linearCheck = true ∨ cell701.check = true :=
  Or.inl (by decide +kernel)

def cell702 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 18, 22], ![12, 60, 156, 444, 540], 13089970/10^8, 372578275/10^8⟩
theorem cell702_ok : cell702.linearCheck = true ∨ cell702.check = true :=
  Or.inl (by decide +kernel)

def cell703 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 18, 23], ![12, 60, 156, 444, 564], 13089970/10^8, 382499702/10^8⟩
theorem cell703_ok : cell703.linearCheck = true ∨ cell703.check = true :=
  Or.inl (by decide +kernel)

def cell704 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 19, 19], ![12, 60, 156, 468, 468], 13089970/10^8, 342164073/10^8⟩
theorem cell704_ok : cell704.linearCheck = true ∨ cell704.check = true :=
  Or.inl (by decide +kernel)

def cell705 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 19, 20], ![12, 60, 156, 468, 492], 13089970/10^8, 364574187/10^8⟩
theorem cell705_ok : cell705.linearCheck = true ∨ cell705.check = true :=
  Or.inl (by decide +kernel)

def cell706 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 19, 21], ![12, 60, 156, 468, 516], 13089970/10^8, 383542770/10^8⟩
theorem cell706_ok : cell706.linearCheck = true ∨ cell706.check = true :=
  Or.inl (by decide +kernel)

def cell707 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 19, 22], ![12, 60, 156, 468, 540], 13089970/10^8, 398348258/10^8⟩
theorem cell707_ok : cell707.linearCheck = true ∨ cell707.check = true :=
  Or.inl (by decide +kernel)

def cell708 : QuadraticCell :=
  ⟨24, ![0, 2, 6, 19, 23], ![12, 60, 156, 468, 564], 13089970/10^8, 408477991/10^8⟩
theorem cell708_ok : cell708.linearCheck = true ∨ cell708.check = true :=
  Or.inl (by decide +kernel)

def cell709 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 7, 10], ![12, 60, 180, 180, 252], 13089970/10^8, 316536423/10^8⟩
theorem cell709_ok : cell709.linearCheck = true ∨ cell709.check = true :=
  Or.inl (by decide +kernel)

def cell710 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 7, 20], ![12, 60, 180, 180, 492], 13089970/10^8, 318193857/10^8⟩
theorem cell710_ok : cell710.linearCheck = true ∨ cell710.check = true :=
  Or.inl (by decide +kernel)

def cell711 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 7, 21], ![12, 60, 180, 180, 516], 13089970/10^8, 343880360/10^8⟩
theorem cell711_ok : cell711.linearCheck = true ∨ cell711.check = true :=
  Or.inl (by decide +kernel)

def cell712 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 8, 21], ![12, 60, 180, 204, 516], 13089970/10^8, 317887795/10^8⟩
theorem cell712_ok : cell712.linearCheck = true ∨ cell712.check = true :=
  Or.inl (by decide +kernel)

def cell713 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 8, 22], ![12, 60, 180, 204, 540], 13089970/10^8, 341820928/10^8⟩
theorem cell713_ok : cell713.linearCheck = true ∨ cell713.check = true :=
  Or.inl (by decide +kernel)

def cell714 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 8, 23], ![12, 60, 180, 204, 564], 13089970/10^8, 362840882/10^8⟩
theorem cell714_ok : cell714.linearCheck = true ∨ cell714.check = true :=
  Or.inl (by decide +kernel)

def cell715 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 9, 14], ![12, 60, 180, 228, 348], 13089970/10^8, 185230001/10^8⟩
theorem cell715_ok : cell715.linearCheck = true ∨ cell715.check = true :=
  Or.inr (by decide +kernel)

def cell716 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 9, 15], ![12, 60, 180, 228, 372], 13089970/10^8, 178498873/10^8⟩
theorem cell716_ok : cell716.linearCheck = true ∨ cell716.check = true :=
  Or.inl (by decide +kernel)

def cell717 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 9, 16], ![12, 60, 180, 228, 396], 13089970/10^8, 182222488/10^8⟩
theorem cell717_ok : cell717.linearCheck = true ∨ cell717.check = true :=
  Or.inr (by decide +kernel)

def cell718 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 9, 22], ![12, 60, 180, 228, 540], 13089970/10^8, 315967047/10^8⟩
theorem cell718_ok : cell718.linearCheck = true ∨ cell718.check = true :=
  Or.inl (by decide +kernel)

def cell719 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 9, 23], ![12, 60, 180, 228, 564], 13089970/10^8, 336848289/10^8⟩
theorem cell719_ok : cell719.linearCheck = true ∨ cell719.check = true :=
  Or.inl (by decide +kernel)

def cell720 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 10, 13], ![12, 60, 180, 252, 324], 13089970/10^8, 175312157/10^8⟩
theorem cell720_ok : cell720.linearCheck = true ∨ cell720.check = true :=
  Or.inl (by decide +kernel)

def cell721 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 10, 14], ![12, 60, 180, 252, 348], 13089970/10^8, 159194487/10^8⟩
theorem cell721_ok : cell721.linearCheck = true ∨ cell721.check = true :=
  Or.inl (by decide +kernel)

def cell722 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 10, 15], ![12, 60, 180, 252, 372], 13089970/10^8, 152470786/10^8⟩
theorem cell722_ok : cell722.linearCheck = true ∨ cell722.check = true :=
  Or.inl (by decide +kernel)

def cell723 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 10, 16], ![12, 60, 180, 252, 396], 13089970/10^8, 156813674/10^8⟩
theorem cell723_ok : cell723.linearCheck = true ∨ cell723.check = true :=
  Or.inl (by decide +kernel)

def cell724 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 10, 17], ![12, 60, 180, 252, 420], 13089970/10^8, 171116660/10^8⟩
theorem cell724_ok : cell724.linearCheck = true ∨ cell724.check = true :=
  Or.inl (by decide +kernel)

def cell725 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 10, 18], ![12, 60, 180, 252, 444], 13089970/10^8, 192350846/10^8⟩
theorem cell725_ok : cell725.linearCheck = true ∨ cell725.check = true :=
  Or.inr (by decide +kernel)

def cell726 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 12], ![12, 60, 180, 276, 300], 13089970/10^8, 171518939/10^8⟩
theorem cell726_ok : cell726.linearCheck = true ∨ cell726.check = true :=
  Or.inl (by decide +kernel)

def cell727 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 13], ![12, 60, 180, 276, 324], 13089970/10^8, 149261980/10^8⟩
theorem cell727_ok : cell727.linearCheck = true ∨ cell727.check = true :=
  Or.inl (by decide +kernel)

def cell728 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 14], ![12, 60, 180, 276, 348], 13089970/10^8, 133609258/10^8⟩
theorem cell728_ok : cell728.linearCheck = true ∨ cell728.check = true :=
  Or.inl (by decide +kernel)

def cell729 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 15], ![12, 60, 180, 276, 372], 13089970/10^8, 128208320/10^8⟩
theorem cell729_ok : cell729.linearCheck = true ∨ cell729.check = true :=
  Or.inl (by decide +kernel)

def cell730 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 16], ![12, 60, 180, 276, 396], 13089970/10^8, 134660027/10^8⟩
theorem cell730_ok : cell730.linearCheck = true ∨ cell730.check = true :=
  Or.inl (by decide +kernel)

def cell731 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 17], ![12, 60, 180, 276, 420], 13089970/10^8, 151075166/10^8⟩
theorem cell731_ok : cell731.linearCheck = true ∨ cell731.check = true :=
  Or.inl (by decide +kernel)

def cell732 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 11, 18], ![12, 60, 180, 276, 444], 13089970/10^8, 173749477/10^8⟩
theorem cell732_ok : cell732.linearCheck = true ∨ cell732.check = true :=
  Or.inl (by decide +kernel)

def cell733 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 12, 12], ![12, 60, 180, 300, 300], 13089970/10^8, 146344644/10^8⟩
theorem cell733_ok : cell733.linearCheck = true ∨ cell733.check = true :=
  Or.inl (by decide +kernel)

def cell734 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 12, 13], ![12, 60, 180, 300, 324], 13089970/10^8, 124874625/10^8⟩
theorem cell734_ok : cell734.linearCheck = true ∨ cell734.check = true :=
  Or.inl (by decide +kernel)

def cell735 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 13, 13], ![12, 60, 180, 324, 324], 13089970/10^8, 105515668/10^8⟩
theorem cell735_ok : cell735.linearCheck = true ∨ cell735.check = true :=
  Or.inl (by decide +kernel)

def cell736 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 14, 16], ![12, 60, 180, 348, 396], 13089970/10^8, 123300623/10^8⟩
theorem cell736_ok : cell736.linearCheck = true ∨ cell736.check = true :=
  Or.inl (by decide +kernel)

def cell737 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 14, 17], ![12, 60, 180, 348, 420], 13089970/10^8, 147957545/10^8⟩
theorem cell737_ok : cell737.linearCheck = true ∨ cell737.check = true :=
  Or.inl (by decide +kernel)

def cell738 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 14, 18], ![12, 60, 180, 348, 444], 13089970/10^8, 174042682/10^8⟩
theorem cell738_ok : cell738.linearCheck = true ∨ cell738.check = true :=
  Or.inl (by decide +kernel)

def cell739 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 15, 16], ![12, 60, 180, 372, 396], 13089970/10^8, 141170560/10^8⟩
theorem cell739_ok : cell739.linearCheck = true ∨ cell739.check = true :=
  Or.inl (by decide +kernel)

def cell740 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 15, 17], ![12, 60, 180, 372, 420], 13089970/10^8, 166726970/10^8⟩
theorem cell740_ok : cell740.linearCheck = true ∨ cell740.check = true :=
  Or.inl (by decide +kernel)

def cell741 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 16, 16], ![12, 60, 180, 396, 396], 13089970/10^8, 164712413/10^8⟩
theorem cell741_ok : cell741.linearCheck = true ∨ cell741.check = true :=
  Or.inl (by decide +kernel)

def cell742 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 17, 21], ![12, 60, 180, 420, 516], 13089970/10^8, 306558854/10^8⟩
theorem cell742_ok : cell742.linearCheck = true ∨ cell742.check = true :=
  Or.inr (by decide +kernel)

def cell743 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 18, 20], ![12, 60, 180, 444, 492], 13089970/10^8, 314375621/10^8⟩
theorem cell743_ok : cell743.linearCheck = true ∨ cell743.check = true :=
  Or.inl (by decide +kernel)

def cell744 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 18, 21], ![12, 60, 180, 444, 516], 13089970/10^8, 332659017/10^8⟩
theorem cell744_ok : cell744.linearCheck = true ∨ cell744.check = true :=
  Or.inl (by decide +kernel)

def cell745 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 18, 22], ![12, 60, 180, 444, 540], 13089970/10^8, 346858435/10^8⟩
theorem cell745_ok : cell745.linearCheck = true ∨ cell745.check = true :=
  Or.inl (by decide +kernel)

def cell746 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 18, 23], ![12, 60, 180, 444, 564], 13089970/10^8, 356539957/10^8⟩
theorem cell746_ok : cell746.linearCheck = true ∨ cell746.check = true :=
  Or.inl (by decide +kernel)

def cell747 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 19, 19], ![12, 60, 180, 468, 468], 13089970/10^8, 317285582/10^8⟩
theorem cell747_ok : cell747.linearCheck = true ∨ cell747.check = true :=
  Or.inl (by decide +kernel)

def cell748 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 19, 20], ![12, 60, 180, 468, 492], 13089970/10^8, 339399029/10^8⟩
theorem cell748_ok : cell748.linearCheck = true ∨ cell748.check = true :=
  Or.inl (by decide +kernel)

def cell749 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 19, 21], ![12, 60, 180, 468, 516], 13089970/10^8, 358053146/10^8⟩
theorem cell749_ok : cell749.linearCheck = true ∨ cell749.check = true :=
  Or.inl (by decide +kernel)

def cell750 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 19, 22], ![12, 60, 180, 468, 540], 13089970/10^8, 372578275/10^8⟩
theorem cell750_ok : cell750.linearCheck = true ∨ cell750.check = true :=
  Or.inl (by decide +kernel)

def cell751 : QuadraticCell :=
  ⟨24, ![0, 2, 7, 19, 23], ![12, 60, 180, 468, 564], 13089970/10^8, 382499702/10^8⟩
theorem cell751_ok : cell751.linearCheck = true ∨ cell751.check = true :=
  Or.inl (by decide +kernel)

def cell752 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 8, 14], ![12, 60, 204, 204, 348], 13089970/10^8, 188357214/10^8⟩
theorem cell752_ok : cell752.linearCheck = true ∨ cell752.check = true :=
  Or.inr (by decide +kernel)

def cell753 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 8, 15], ![12, 60, 204, 204, 372], 13089970/10^8, 180768837/10^8⟩
theorem cell753_ok : cell753.linearCheck = true ∨ cell753.check = true :=
  Or.inr (by decide +kernel)

def cell754 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 8, 16], ![12, 60, 204, 204, 396], 13089970/10^8, 183553367/10^8⟩
theorem cell754_ok : cell754.linearCheck = true ∨ cell754.check = true :=
  Or.inr (by decide +kernel)

def cell755 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 8, 22], ![12, 60, 204, 204, 540], 13089970/10^8, 315947935/10^8⟩
theorem cell755_ok : cell755.linearCheck = true ∨ cell755.check = true :=
  Or.inl (by decide +kernel)

def cell756 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 8, 23], ![12, 60, 204, 204, 564], 13089970/10^8, 337151736/10^8⟩
theorem cell756_ok : cell756.linearCheck = true ∨ cell756.check = true :=
  Or.inl (by decide +kernel)

def cell757 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 13], ![12, 60, 204, 228, 324], 13089970/10^8, 181757900/10^8⟩
theorem cell757_ok : cell757.linearCheck = true ∨ cell757.check = true :=
  Or.inr (by decide +kernel)

def cell758 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 14], ![12, 60, 204, 228, 348], 13089970/10^8, 164204089/10^8⟩
theorem cell758_ok : cell758.linearCheck = true ∨ cell758.check = true :=
  Or.inl (by decide +kernel)

def cell759 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 15], ![12, 60, 204, 228, 372], 13089970/10^8, 155441034/10^8⟩
theorem cell759_ok : cell759.linearCheck = true ∨ cell759.check = true :=
  Or.inl (by decide +kernel)

def cell760 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 16], ![12, 60, 204, 228, 396], 13089970/10^8, 157555131/10^8⟩
theorem cell760_ok : cell760.linearCheck = true ∨ cell760.check = true :=
  Or.inl (by decide +kernel)

def cell761 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 17], ![12, 60, 204, 228, 420], 13089970/10^8, 170008826/10^8⟩
theorem cell761_ok : cell761.linearCheck = true ∨ cell761.check = true :=
  Or.inl (by decide +kernel)

def cell762 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 18], ![12, 60, 204, 228, 444], 13089970/10^8, 190058036/10^8⟩
theorem cell762_ok : cell762.linearCheck = true ∨ cell762.check = true :=
  Or.inr (by decide +kernel)

def cell763 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 9, 23], ![12, 60, 204, 228, 564], 13089970/10^8, 311128724/10^8⟩
theorem cell763_ok : cell763.linearCheck = true ∨ cell763.check = true :=
  Or.inl (by decide +kernel)

def cell764 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 10, 14], ![12, 60, 204, 252, 348], 13089970/10^8, 138477717/10^8⟩
theorem cell764_ok : cell764.linearCheck = true ∨ cell764.check = true :=
  Or.inl (by decide +kernel)

def cell765 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 10, 15], ![12, 60, 204, 252, 372], 13089970/10^8, 129335889/10^8⟩
theorem cell765_ok : cell765.linearCheck = true ∨ cell765.check = true :=
  Or.inl (by decide +kernel)

def cell766 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 10, 18], ![12, 60, 204, 252, 444], 13089970/10^8, 166293923/10^8⟩
theorem cell766_ok : cell766.linearCheck = true ∨ cell766.check = true :=
  Or.inl (by decide +kernel)

def cell767 : QuadraticCell :=
  ⟨24, ![0, 2, 8, 10, 19], ![12, 60, 204, 252, 468], 13089970/10^8, 191197985/10^8⟩
theorem cell767_ok : cell767.linearCheck = true ∨ cell767.check = true :=
  Or.inr (by decide +kernel)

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
end Profiles24_384_768
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_384_768.all_physical
