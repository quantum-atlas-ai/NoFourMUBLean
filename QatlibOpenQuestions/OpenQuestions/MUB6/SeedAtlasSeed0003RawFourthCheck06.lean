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

private theorem errSym06 : ∀ j : Fin 256, errorNum 6 j=errorNum 6 (canonical j) := by decide +kernel
private theorem roundedSym06 : ∀ j : Fin 256, rounded 6 j=rounded 6 (canonical j) := by decide +kernel
private theorem repChecked06 : ∀ k : Fin 35, errCheck 6 (rep k)=true := by decide +kernel
theorem row06 : ∀ j : Fin 256, errCheck 6 j=true :=
  checked_of_rep 6 errSym06 roundedSym06 repChecked06

private theorem errSym07 : ∀ j : Fin 256, errorNum 7 j=errorNum 7 (canonical j) := by decide +kernel
private theorem roundedSym07 : ∀ j : Fin 256, rounded 7 j=rounded 7 (canonical j) := by decide +kernel
private theorem repChecked07 : ∀ k : Fin 35, errCheck 7 (rep k)=true := by decide +kernel
theorem row07 : ∀ j : Fin 256, errCheck 7 j=true :=
  checked_of_rep 7 errSym07 roundedSym07 repChecked07

private theorem errSym08 : ∀ j : Fin 256, errorNum 8 j=errorNum 8 (canonical j) := by decide +kernel
private theorem roundedSym08 : ∀ j : Fin 256, rounded 8 j=rounded 8 (canonical j) := by decide +kernel
private theorem repChecked08 : ∀ k : Fin 35, errCheck 8 (rep k)=true := by decide +kernel
theorem row08 : ∀ j : Fin 256, errCheck 8 j=true :=
  checked_of_rep 8 errSym08 roundedSym08 repChecked08
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
