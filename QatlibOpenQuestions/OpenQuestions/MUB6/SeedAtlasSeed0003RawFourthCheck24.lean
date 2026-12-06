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

private theorem errSym24 : ∀ j : Fin 256, errorNum 24 j=errorNum 24 (canonical j) := by decide +kernel
private theorem roundedSym24 : ∀ j : Fin 256, rounded 24 j=rounded 24 (canonical j) := by decide +kernel
private theorem repChecked24 : ∀ k : Fin 35, errCheck 24 (rep k)=true := by decide +kernel
theorem row24 : ∀ j : Fin 256, errCheck 24 j=true :=
  checked_of_rep 24 errSym24 roundedSym24 repChecked24

private theorem errSym25 : ∀ j : Fin 256, errorNum 25 j=errorNum 25 (canonical j) := by decide +kernel
private theorem roundedSym25 : ∀ j : Fin 256, rounded 25 j=rounded 25 (canonical j) := by decide +kernel
private theorem repChecked25 : ∀ k : Fin 35, errCheck 25 (rep k)=true := by decide +kernel
theorem row25 : ∀ j : Fin 256, errCheck 25 j=true :=
  checked_of_rep 25 errSym25 roundedSym25 repChecked25

private theorem errSym26 : ∀ j : Fin 256, errorNum 26 j=errorNum 26 (canonical j) := by decide +kernel
private theorem roundedSym26 : ∀ j : Fin 256, rounded 26 j=rounded 26 (canonical j) := by decide +kernel
private theorem repChecked26 : ∀ k : Fin 35, errCheck 26 (rep k)=true := by decide +kernel
theorem row26 : ∀ j : Fin 256, errCheck 26 j=true :=
  checked_of_rep 26 errSym26 roundedSym26 repChecked26
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
