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

private theorem errSym12 : ∀ j : Fin 256, errorNum 12 j=errorNum 12 (canonical j) := by decide +kernel
private theorem roundedSym12 : ∀ j : Fin 256, rounded 12 j=rounded 12 (canonical j) := by decide +kernel
private theorem repChecked12 : ∀ k : Fin 35, errCheck 12 (rep k)=true := by decide +kernel
theorem row12 : ∀ j : Fin 256, errCheck 12 j=true :=
  checked_of_rep 12 errSym12 roundedSym12 repChecked12

private theorem errSym13 : ∀ j : Fin 256, errorNum 13 j=errorNum 13 (canonical j) := by decide +kernel
private theorem roundedSym13 : ∀ j : Fin 256, rounded 13 j=rounded 13 (canonical j) := by decide +kernel
private theorem repChecked13 : ∀ k : Fin 35, errCheck 13 (rep k)=true := by decide +kernel
theorem row13 : ∀ j : Fin 256, errCheck 13 j=true :=
  checked_of_rep 13 errSym13 roundedSym13 repChecked13

private theorem errSym14 : ∀ j : Fin 256, errorNum 14 j=errorNum 14 (canonical j) := by decide +kernel
private theorem roundedSym14 : ∀ j : Fin 256, rounded 14 j=rounded 14 (canonical j) := by decide +kernel
private theorem repChecked14 : ∀ k : Fin 35, errCheck 14 (rep k)=true := by decide +kernel
theorem row14 : ∀ j : Fin 256, errCheck 14 j=true :=
  checked_of_rep 14 errSym14 roundedSym14 repChecked14
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
