module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthSymmetry
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
open FourthSymmetry (canonical rep)

private theorem errSym21 : ∀ j : Fin 256, errorNum 21 j=errorNum 21 (canonical j) := by decide +kernel
private theorem roundedSym21 : ∀ j : Fin 256, rounded 21 j=rounded 21 (canonical j) := by decide +kernel
private theorem repChecked21 : ∀ k : Fin 35, errCheck 21 (rep k)=true := by decide +kernel
theorem row21 : ∀ j : Fin 256, errCheck 21 j=true :=
  checked_of_rep 21 errSym21 roundedSym21 repChecked21

private theorem errSym22 : ∀ j : Fin 256, errorNum 22 j=errorNum 22 (canonical j) := by decide +kernel
private theorem roundedSym22 : ∀ j : Fin 256, rounded 22 j=rounded 22 (canonical j) := by decide +kernel
private theorem repChecked22 : ∀ k : Fin 35, errCheck 22 (rep k)=true := by decide +kernel
theorem row22 : ∀ j : Fin 256, errCheck 22 j=true :=
  checked_of_rep 22 errSym22 roundedSym22 repChecked22

private theorem errSym23 : ∀ j : Fin 256, errorNum 23 j=errorNum 23 (canonical j) := by decide +kernel
private theorem roundedSym23 : ∀ j : Fin 256, rounded 23 j=rounded 23 (canonical j) := by decide +kernel
private theorem repChecked23 : ∀ k : Fin 35, errCheck 23 (rep k)=true := by decide +kernel
theorem row23 : ∀ j : Fin 256, errCheck 23 j=true :=
  checked_of_rep 23 errSym23 roundedSym23 repChecked23
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
