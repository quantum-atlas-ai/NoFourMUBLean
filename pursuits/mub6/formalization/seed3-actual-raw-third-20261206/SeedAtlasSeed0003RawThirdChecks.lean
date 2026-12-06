module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck00
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck03
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck06
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck09
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck12
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck15
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck18
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck21
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck24
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdCheck27
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawThird
open NormalGram (K)
theorem all_entries (i : K) (j : Fin 64) : errCheck i j = true := by
  fin_cases i
  · exact row00 j
  · exact row01 j
  · exact row02 j
  · exact row03 j
  · exact row04 j
  · exact row05 j
  · exact row06 j
  · exact row07 j
  · exact row08 j
  · exact row09 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
  · exact row21 j
  · exact row22 j
  · exact row23 j
  · exact row24 j
  · exact row25 j
  · exact row26 j
  · exact row27 j
  · exact row28 j
  · exact row29 j
theorem error_binding (i : K) (j : Fin 64) :
    errorNum i j=|roundingScale*midNum i j-rounded i j*coefficientScale|+roundingScale*radNum i j :=
  of_decide_eq_true (all_entries i j)
theorem mass_checked : (∑ i, ∑ j, errorNum i j^2)*(125000:ℤ)^2 ≤
    137^2*(roundingScale*coefficientScale)^2 := by decide +kernel
#print axioms error_binding
#print axioms mass_checked
run_cmd do
  for decl in [``error_binding,``mass_checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawThird
