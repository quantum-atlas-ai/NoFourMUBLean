module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange0
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange1
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange2
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange3
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange4
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange5
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange6
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange7
import Lean.Util.CollectAxioms

/-!
# Complete classification of all original M=12 Tao boxes

oq_supports: mub6
-/

public section

namespace QatlibOpenQuestions.MUB6.TaoM12

theorem all_originals (n : Fin 248832) (hp : survivingParent n.val = true) :
    (∃ k : Fin 24240, retainedId k = n.val) ∨
      ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,
        OriginalMatch n.val c j p neg w := by
  by_cases h4 : n.val < 124416
  ·
    by_cases h2 : n.val < 62208
    ·
      by_cases h1 : n.val < 31104
      ·
        exact Range0to31104.classified n.val (by omega) (by omega) hp
      ·
        exact Range31104to62208.classified n.val (by omega) (by omega) hp
    ·
      by_cases h3 : n.val < 93312
      ·
        exact Range62208to93312.classified n.val (by omega) (by omega) hp
      ·
        exact Range93312to124416.classified n.val (by omega) (by omega) hp
  ·
    by_cases h6 : n.val < 186624
    ·
      by_cases h5 : n.val < 155520
      ·
        exact Range124416to155520.classified n.val (by omega) (by omega) hp
      ·
        exact Range155520to186624.classified n.val (by omega) (by omega) hp
    ·
      by_cases h7 : n.val < 217728
      ·
        exact Range186624to217728.classified n.val (by omega) (by omega) hp
      ·
        exact Range217728to248832.classified n.val (by omega) (by omega) hp

run_cmd do
  for ax in ← Lean.collectAxioms ``all_originals do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"

end QatlibOpenQuestions.MUB6.TaoM12
