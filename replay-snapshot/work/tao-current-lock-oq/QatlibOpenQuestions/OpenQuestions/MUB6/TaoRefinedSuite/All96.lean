module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From0
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From20480
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From40960
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From61440
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From81920
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From102400
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From122880
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From143360
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From163840
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From184320
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From204800
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From225280
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Range96From245760
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From0
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From384
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From768
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From1152
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From1536
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From1920
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From2304
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From2688
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From3072
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From3456
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From3840
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From4224
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From4608
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From4992
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter96From5376
import Lean.Util.CollectAxioms

/-!
# Every actual M=96 candidate has a physical classification

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace All96

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

theorem inputs (n : Nat) (hn : n < 32*level96.parents) : Classified level96 n := by
  have bound : n < 261120 := hn
  by_cases h6 : n < 122880
  ·
    by_cases h3 : n < 61440
    ·
      by_cases h1 : n < 20480
      ·
        exact M96Range0to20480.all_originals n (by omega) (by omega)
      ·
        by_cases h2 : n < 40960
        ·
          exact M96Range20480to40960.all_originals n (by omega) (by omega)
        ·
          exact M96Range40960to61440.all_originals n (by omega) (by omega)
    ·
      by_cases h4 : n < 81920
      ·
        exact M96Range61440to81920.all_originals n (by omega) (by omega)
      ·
        by_cases h5 : n < 102400
        ·
          exact M96Range81920to102400.all_originals n (by omega) (by omega)
        ·
          exact M96Range102400to122880.all_originals n (by omega) (by omega)
  ·
    by_cases h9 : n < 184320
    ·
      by_cases h7 : n < 143360
      ·
        exact M96Range122880to143360.all_originals n (by omega) (by omega)
      ·
        by_cases h8 : n < 163840
        ·
          exact M96Range143360to163840.all_originals n (by omega) (by omega)
        ·
          exact M96Range163840to184320.all_originals n (by omega) (by omega)
    ·
      by_cases h11 : n < 225280
      ·
        by_cases h10 : n < 204800
        ·
          exact M96Range184320to204800.all_originals n (by omega) (by omega)
        ·
          exact M96Range204800to225280.all_originals n (by omega) (by omega)
      ·
        by_cases h12 : n < 245760
        ·
          exact M96Range225280to245760.all_originals n (by omega) (by omega)
        ·
          exact M96Range245760to261120.all_originals n (by omega) (by omega)

theorem templates : HasProfiles level96 := by
  intro j hj
  have bound : j < 5631 := hj
  by_cases h7 : j < 2688
  ·
    by_cases h3 : j < 1152
    ·
      by_cases h1 : j < 384
      ·
        exact Adapter96From0.supply j (by omega) (by omega)
      ·
        by_cases h2 : j < 768
        ·
          exact Adapter96From384.supply j (by omega) (by omega)
        ·
          exact Adapter96From768.supply j (by omega) (by omega)
    ·
      by_cases h5 : j < 1920
      ·
        by_cases h4 : j < 1536
        ·
          exact Adapter96From1152.supply j (by omega) (by omega)
        ·
          exact Adapter96From1536.supply j (by omega) (by omega)
      ·
        by_cases h6 : j < 2304
        ·
          exact Adapter96From1920.supply j (by omega) (by omega)
        ·
          exact Adapter96From2304.supply j (by omega) (by omega)
  ·
    by_cases h11 : j < 4224
    ·
      by_cases h9 : j < 3456
      ·
        by_cases h8 : j < 3072
        ·
          exact Adapter96From2688.supply j (by omega) (by omega)
        ·
          exact Adapter96From3072.supply j (by omega) (by omega)
      ·
        by_cases h10 : j < 3840
        ·
          exact Adapter96From3456.supply j (by omega) (by omega)
        ·
          exact Adapter96From3840.supply j (by omega) (by omega)
    ·
      by_cases h13 : j < 4992
      ·
        by_cases h12 : j < 4608
        ·
          exact Adapter96From4224.supply j (by omega) (by omega)
        ·
          exact Adapter96From4608.supply j (by omega) (by omega)
      ·
        by_cases h14 : j < 5376
        ·
          exact Adapter96From4992.supply j (by omega) (by omega)
        ·
          exact Adapter96From5376.supply j (by omega) (by omega)

theorem physical : PhysicalClassification level96 :=
  physical_classification (s := level96) (by decide) templates inputs

run_cmd do
  for a in ← Lean.collectAxioms ``physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end All96
end QatlibOpenQuestions.MUB6.TaoRefined
