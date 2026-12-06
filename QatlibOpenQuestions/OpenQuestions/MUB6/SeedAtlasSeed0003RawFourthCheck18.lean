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

private theorem errSym18 : ∀ j : Fin 256, errorNum 18 j=errorNum 18 (canonical j) := by decide +kernel
private theorem roundedSym18 : ∀ j : Fin 256, rounded 18 j=rounded 18 (canonical j) := by decide +kernel
private theorem repChecked18 : ∀ k : Fin 35, errCheck 18 (rep k)=true := by decide +kernel
theorem row18 : ∀ j : Fin 256, errCheck 18 j=true :=
  checked_of_rep 18 errSym18 roundedSym18 repChecked18

private theorem errSym19 : ∀ j : Fin 256, errorNum 19 j=errorNum 19 (canonical j) := by decide +kernel
private theorem roundedSym19 : ∀ j : Fin 256, rounded 19 j=rounded 19 (canonical j) := by decide +kernel
private theorem repChecked19 : ∀ k : Fin 35, errCheck 19 (rep k)=true := by decide +kernel
theorem row19 : ∀ j : Fin 256, errCheck 19 j=true :=
  checked_of_rep 19 errSym19 roundedSym19 repChecked19

private theorem errSym20 : ∀ j : Fin 256, errorNum 20 j=errorNum 20 (canonical j) := by decide +kernel
private theorem roundedSym20 : ∀ j : Fin 256, rounded 20 j=rounded 20 (canonical j) := by decide +kernel
private theorem repChecked20 : ∀ k : Fin 35, errCheck 20 (rep k)=true := by decide +kernel
theorem row20 : ∀ j : Fin 256, errCheck 20 j=true :=
  checked_of_rep 20 errSym20 roundedSym20 repChecked20
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
