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

private theorem errSym27 : ∀ j : Fin 256, errorNum 27 j=errorNum 27 (canonical j) := by decide +kernel
private theorem roundedSym27 : ∀ j : Fin 256, rounded 27 j=rounded 27 (canonical j) := by decide +kernel
private theorem repChecked27 : ∀ k : Fin 35, errCheck 27 (rep k)=true := by decide +kernel
theorem row27 : ∀ j : Fin 256, errCheck 27 j=true :=
  checked_of_rep 27 errSym27 roundedSym27 repChecked27

private theorem errSym28 : ∀ j : Fin 256, errorNum 28 j=errorNum 28 (canonical j) := by decide +kernel
private theorem roundedSym28 : ∀ j : Fin 256, rounded 28 j=rounded 28 (canonical j) := by decide +kernel
private theorem repChecked28 : ∀ k : Fin 35, errCheck 28 (rep k)=true := by decide +kernel
theorem row28 : ∀ j : Fin 256, errCheck 28 j=true :=
  checked_of_rep 28 errSym28 roundedSym28 repChecked28

private theorem errSym29 : ∀ j : Fin 256, errorNum 29 j=errorNum 29 (canonical j) := by decide +kernel
private theorem roundedSym29 : ∀ j : Fin 256, rounded 29 j=rounded 29 (canonical j) := by decide +kernel
private theorem repChecked29 : ∀ k : Fin 35, errCheck 29 (rep k)=true := by decide +kernel
theorem row29 : ∀ j : Fin 256, errCheck 29 j=true :=
  checked_of_rep 29 errSym29 roundedSym29 repChecked29
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
