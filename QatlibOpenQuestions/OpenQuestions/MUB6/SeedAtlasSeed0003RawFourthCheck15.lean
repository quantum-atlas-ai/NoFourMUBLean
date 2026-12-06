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

private theorem errSym15 : ∀ j : Fin 256, errorNum 15 j=errorNum 15 (canonical j) := by decide +kernel
private theorem roundedSym15 : ∀ j : Fin 256, rounded 15 j=rounded 15 (canonical j) := by decide +kernel
private theorem repChecked15 : ∀ k : Fin 35, errCheck 15 (rep k)=true := by decide +kernel
theorem row15 : ∀ j : Fin 256, errCheck 15 j=true :=
  checked_of_rep 15 errSym15 roundedSym15 repChecked15

private theorem errSym16 : ∀ j : Fin 256, errorNum 16 j=errorNum 16 (canonical j) := by decide +kernel
private theorem roundedSym16 : ∀ j : Fin 256, rounded 16 j=rounded 16 (canonical j) := by decide +kernel
private theorem repChecked16 : ∀ k : Fin 35, errCheck 16 (rep k)=true := by decide +kernel
theorem row16 : ∀ j : Fin 256, errCheck 16 j=true :=
  checked_of_rep 16 errSym16 roundedSym16 repChecked16

private theorem errSym17 : ∀ j : Fin 256, errorNum 17 j=errorNum 17 (canonical j) := by decide +kernel
private theorem roundedSym17 : ∀ j : Fin 256, rounded 17 j=rounded 17 (canonical j) := by decide +kernel
private theorem repChecked17 : ∀ k : Fin 35, errCheck 17 (rep k)=true := by decide +kernel
theorem row17 : ∀ j : Fin 256, errCheck 17 j=true :=
  checked_of_rep 17 errSym17 roundedSym17 repChecked17
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
