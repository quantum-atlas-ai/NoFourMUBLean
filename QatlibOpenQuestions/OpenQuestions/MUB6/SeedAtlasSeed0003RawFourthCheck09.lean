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

private theorem errSym09 : ∀ j : Fin 256, errorNum 9 j=errorNum 9 (canonical j) := by decide +kernel
private theorem roundedSym09 : ∀ j : Fin 256, rounded 9 j=rounded 9 (canonical j) := by decide +kernel
private theorem repChecked09 : ∀ k : Fin 35, errCheck 9 (rep k)=true := by decide +kernel
theorem row09 : ∀ j : Fin 256, errCheck 9 j=true :=
  checked_of_rep 9 errSym09 roundedSym09 repChecked09

private theorem errSym10 : ∀ j : Fin 256, errorNum 10 j=errorNum 10 (canonical j) := by decide +kernel
private theorem roundedSym10 : ∀ j : Fin 256, rounded 10 j=rounded 10 (canonical j) := by decide +kernel
private theorem repChecked10 : ∀ k : Fin 35, errCheck 10 (rep k)=true := by decide +kernel
theorem row10 : ∀ j : Fin 256, errCheck 10 j=true :=
  checked_of_rep 10 errSym10 roundedSym10 repChecked10

private theorem errSym11 : ∀ j : Fin 256, errorNum 11 j=errorNum 11 (canonical j) := by decide +kernel
private theorem roundedSym11 : ∀ j : Fin 256, rounded 11 j=rounded 11 (canonical j) := by decide +kernel
private theorem repChecked11 : ∀ k : Fin 35, errCheck 11 (rep k)=true := by decide +kernel
theorem row11 : ∀ j : Fin 256, errCheck 11 j=true :=
  checked_of_rep 11 errSym11 roundedSym11 repChecked11
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
