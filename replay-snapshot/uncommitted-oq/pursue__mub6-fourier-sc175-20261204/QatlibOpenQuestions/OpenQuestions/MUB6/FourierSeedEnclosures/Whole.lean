module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group01
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group02
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group03
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group04
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group05
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group06
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group07
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group08
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group09
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group10
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group11
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group12
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group13
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group14
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group15
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group16
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group17
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group18
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group19
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group20
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group21
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group22
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group23
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group24
import Lean.Util.CollectAxioms

/-! Certified subset of original seed phase enclosures in the Fourier neighborhood.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierSeedReuse.Whole

/-- The 97 checked phase enclosures, paired with their published seed identifiers. -/
def records : List (Fin 2775 × {s : Witness // s.check = true}) := [Group00.records,Group01.records,Group02.records,Group03.records,Group04.records,Group05.records,Group06.records,Group07.records,Group08.records,Group09.records,Group10.records,Group11.records,Group12.records,Group13.records,Group14.records,Group15.records,Group16.records,Group17.records,Group18.records,Group19.records,Group20.records,Group21.records,Group22.records,Group23.records,Group24.records].flatten

/-- The exact original identifiers of the checked charts in increasing order. -/
theorem identifiers : records.map Prod.fst = [2346,2569,2598,2634,2649,2656,2657,2662,2666,2669,2670,2671,2677,2678,2679,2680,2681,2683,2685,2687,2688,2689,2690,2692,2693,2697,2700,2701,2702,2703,2706,2708,2709,2711,2712,2713,2714,2715,2716,2717,2718,2719,2720,2721,2722,2723,2724,2725,2726,2727,2728,2729,2730,2731,2732,2733,2734,2735,2736,2737,2738,2739,2740,2741,2742,2743,2744,2745,2746,2747,2748,2749,2750,2751,2752,2753,2754,2755,2756,2757,2758,2759,2760,2761,2762,2763,2764,2765,2766,2767,2768,2769,2770,2771,2772,2773,2774] := by decide +kernel

/-- Exactly 97 source enclosures have been materialized. -/
theorem count : records.length = 97 := by decide +kernel

/-- Every record has the real projected center bound consumed by the Fourier geometry. -/
theorem centers (i : Fin records.length) :
    let s := (records.get i).2.val
    (∑ p : Index, (centered s.offset p.1 p.2)^2) ≤ (s.budget : ℝ)^2 :=
  center_bound _ (records.get i).2.property

#print axioms centers
run_cmd do
  for decl in #[``identifiers, ``count, ``centers] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end QatlibOpenQuestions.MUB6.FourierSeedReuse.Whole
