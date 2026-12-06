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

private theorem errSym03 : ∀ j : Fin 256, errorNum 3 j=errorNum 3 (canonical j) := by decide +kernel
private theorem roundedSym03 : ∀ j : Fin 256, rounded 3 j=rounded 3 (canonical j) := by decide +kernel
private theorem repChecked03 : ∀ k : Fin 35, errCheck 3 (rep k)=true := by decide +kernel
theorem row03 : ∀ j : Fin 256, errCheck 3 j=true :=
  checked_of_rep 3 errSym03 roundedSym03 repChecked03

private theorem errSym04 : ∀ j : Fin 256, errorNum 4 j=errorNum 4 (canonical j) := by decide +kernel
private theorem roundedSym04 : ∀ j : Fin 256, rounded 4 j=rounded 4 (canonical j) := by decide +kernel
private theorem repChecked04 : ∀ k : Fin 35, errCheck 4 (rep k)=true := by decide +kernel
theorem row04 : ∀ j : Fin 256, errCheck 4 j=true :=
  checked_of_rep 4 errSym04 roundedSym04 repChecked04

private theorem errSym05 : ∀ j : Fin 256, errorNum 5 j=errorNum 5 (canonical j) := by decide +kernel
private theorem roundedSym05 : ∀ j : Fin 256, rounded 5 j=rounded 5 (canonical j) := by decide +kernel
private theorem repChecked05 : ∀ k : Fin 35, errCheck 5 (rep k)=true := by decide +kernel
theorem row05 : ∀ j : Fin 256, errCheck 5 j=true :=
  checked_of_rep 5 errSym05 roundedSym05 repChecked05
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
