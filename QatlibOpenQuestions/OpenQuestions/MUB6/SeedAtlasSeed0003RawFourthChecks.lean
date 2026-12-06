module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthMass
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck00
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck03
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck06
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck09
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck12
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck15
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck18
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck21
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck24
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthCheck27
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
open NormalGram (K)
theorem all_entries (i : K) (j : Fin 256) : errCheck i j = true := by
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
theorem error_binding (i : K) (j : Fin 256) :
    errorNum i j=|roundingScale*midNum i j-rounded i j*coefficientScale|+roundingScale*radNum i j :=
  of_decide_eq_true (all_entries i j)
theorem mass_checked : (∑ i, ∑ j, errorNum i j^2)*(1000000:ℤ)^2 ≤
    327^2*(roundingScale*coefficientScale)^2 := mass_bound
#print axioms error_binding
#print axioms mass_checked
run_cmd do
  for decl in [``error_binding,``mass_checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
