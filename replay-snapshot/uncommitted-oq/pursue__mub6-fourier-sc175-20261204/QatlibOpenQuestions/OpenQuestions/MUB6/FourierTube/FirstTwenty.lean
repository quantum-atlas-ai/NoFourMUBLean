module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Affine
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group01
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group02
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group03
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group04
import Lean.Util.CollectAxioms

/-!
# The released affine Fourier fits on their original atlas entries
oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.FourierTube.FirstTwenty
open FourierSeedReuse

/-- Each explicit source proof is stored together with the actual identifier and parameter witness it checks. -/
structure Row where
  entry : Fin 2775 × {s : Witness // s.check = true}
  fit : FourierTube.Fit
  accepted : FourierTube.checks entry.2.val fit = true

/-- The first twenty published Fourier affine records, paired with the directly checked tangent approximation at that same seed. -/
def original : List Row := [
  ⟨(2346,⟨FourierSeedReuse.Group00.seed2346,FourierSeedReuse.Group00.seed2346_checked⟩),FourierTube.Group00.fit2346,FourierTube.Group00.valid2346⟩,
  ⟨(2569,⟨FourierSeedReuse.Group00.seed2569,FourierSeedReuse.Group00.seed2569_checked⟩),FourierTube.Group00.fit2569,FourierTube.Group00.valid2569⟩,
  ⟨(2598,⟨FourierSeedReuse.Group00.seed2598,FourierSeedReuse.Group00.seed2598_checked⟩),FourierTube.Group00.fit2598,FourierTube.Group00.valid2598⟩,
  ⟨(2634,⟨FourierSeedReuse.Group00.seed2634,FourierSeedReuse.Group00.seed2634_checked⟩),FourierTube.Group00.fit2634,FourierTube.Group00.valid2634⟩,
  ⟨(2649,⟨FourierSeedReuse.Group01.seed2649,FourierSeedReuse.Group01.seed2649_checked⟩),FourierTube.Group01.fit2649,FourierTube.Group01.valid2649⟩,
  ⟨(2656,⟨FourierSeedReuse.Group01.seed2656,FourierSeedReuse.Group01.seed2656_checked⟩),FourierTube.Group01.fit2656,FourierTube.Group01.valid2656⟩,
  ⟨(2657,⟨FourierSeedReuse.Group01.seed2657,FourierSeedReuse.Group01.seed2657_checked⟩),FourierTube.Group01.fit2657,FourierTube.Group01.valid2657⟩,
  ⟨(2662,⟨FourierSeedReuse.Group01.seed2662,FourierSeedReuse.Group01.seed2662_checked⟩),FourierTube.Group01.fit2662,FourierTube.Group01.valid2662⟩,
  ⟨(2666,⟨FourierSeedReuse.Group02.seed2666,FourierSeedReuse.Group02.seed2666_checked⟩),FourierTube.Group02.fit2666,FourierTube.Group02.valid2666⟩,
  ⟨(2669,⟨FourierSeedReuse.Group02.seed2669,FourierSeedReuse.Group02.seed2669_checked⟩),FourierTube.Group02.fit2669,FourierTube.Group02.valid2669⟩,
  ⟨(2670,⟨FourierSeedReuse.Group02.seed2670,FourierSeedReuse.Group02.seed2670_checked⟩),FourierTube.Group02.fit2670,FourierTube.Group02.valid2670⟩,
  ⟨(2671,⟨FourierSeedReuse.Group02.seed2671,FourierSeedReuse.Group02.seed2671_checked⟩),FourierTube.Group02.fit2671,FourierTube.Group02.valid2671⟩,
  ⟨(2677,⟨FourierSeedReuse.Group03.seed2677,FourierSeedReuse.Group03.seed2677_checked⟩),FourierTube.Group03.fit2677,FourierTube.Group03.valid2677⟩,
  ⟨(2678,⟨FourierSeedReuse.Group03.seed2678,FourierSeedReuse.Group03.seed2678_checked⟩),FourierTube.Group03.fit2678,FourierTube.Group03.valid2678⟩,
  ⟨(2679,⟨FourierSeedReuse.Group03.seed2679,FourierSeedReuse.Group03.seed2679_checked⟩),FourierTube.Group03.fit2679,FourierTube.Group03.valid2679⟩,
  ⟨(2680,⟨FourierSeedReuse.Group03.seed2680,FourierSeedReuse.Group03.seed2680_checked⟩),FourierTube.Group03.fit2680,FourierTube.Group03.valid2680⟩,
  ⟨(2681,⟨FourierSeedReuse.Group04.seed2681,FourierSeedReuse.Group04.seed2681_checked⟩),FourierTube.Group04.fit2681,FourierTube.Group04.valid2681⟩,
  ⟨(2683,⟨FourierSeedReuse.Group04.seed2683,FourierSeedReuse.Group04.seed2683_checked⟩),FourierTube.Group04.fit2683,FourierTube.Group04.valid2683⟩,
  ⟨(2685,⟨FourierSeedReuse.Group04.seed2685,FourierSeedReuse.Group04.seed2685_checked⟩),FourierTube.Group04.fit2685,FourierTube.Group04.valid2685⟩,
  ⟨(2687,⟨FourierSeedReuse.Group04.seed2687,FourierSeedReuse.Group04.seed2687_checked⟩),FourierTube.Group04.fit2687,FourierTube.Group04.valid2687⟩]

/-- The ordered source entries agree with the first five groups of the original release. -/
theorem same_entries : original.map Row.entry =
    FourierSeedReuse.Group00.records ++ FourierSeedReuse.Group01.records ++
      FourierSeedReuse.Group02.records ++ FourierSeedReuse.Group03.records ++
      FourierSeedReuse.Group04.records := rfl


/-- The actual stored error, with the released normal budget, is bounded uniformly on all twenty original Fourier affine balls. -/
theorem tube_at (i : Fin original.length) :
    let row := original.get i
    let s := row.entry.2.val
    ∀ (w : Fin 4 → ℝ), Real.sqrt (∑ k, w k^2) ≤ s.radius →
      ∀ (e : EuclideanSpace ℝ Index), ‖e‖ ≤ s.normal →
      ‖centerError s row.fit + (∑ k, w k • directionError s row.fit k) + e‖ ≤ 1/50 := by
  dsimp only
  intro w hw e he
  exact whole_tube _ _ (original.get i).accepted w hw e he

#print axioms same_entries
#print axioms tube_at
run_cmd do
  for decl in #[``same_entries, ``tube_at] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end QatlibOpenQuestions.MUB6.FourierTube.FirstTwenty
