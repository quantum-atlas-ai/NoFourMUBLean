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

private theorem errSym00 : ∀ j : Fin 256, errorNum 0 j=errorNum 0 (canonical j) := by decide +kernel
private theorem roundedSym00 : ∀ j : Fin 256, rounded 0 j=rounded 0 (canonical j) := by decide +kernel
private theorem repChecked00 : ∀ k : Fin 35, errCheck 0 (rep k)=true := by decide +kernel
theorem row00 : ∀ j : Fin 256, errCheck 0 j=true :=
  checked_of_rep 0 errSym00 roundedSym00 repChecked00

private theorem errSym01 : ∀ j : Fin 256, errorNum 1 j=errorNum 1 (canonical j) := by decide +kernel
private theorem roundedSym01 : ∀ j : Fin 256, rounded 1 j=rounded 1 (canonical j) := by decide +kernel
private theorem repChecked01 : ∀ k : Fin 35, errCheck 1 (rep k)=true := by decide +kernel
theorem row01 : ∀ j : Fin 256, errCheck 1 j=true :=
  checked_of_rep 1 errSym01 roundedSym01 repChecked01

private theorem errSym02 : ∀ j : Fin 256, errorNum 2 j=errorNum 2 (canonical j) := by decide +kernel
private theorem roundedSym02 : ∀ j : Fin 256, rounded 2 j=rounded 2 (canonical j) := by decide +kernel
private theorem repChecked02 : ∀ k : Fin 35, errCheck 2 (rep k)=true := by decide +kernel
theorem row02 : ∀ j : Fin 256, errCheck 2 j=true :=
  checked_of_rep 2 errSym02 roundedSym02 repChecked02
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
