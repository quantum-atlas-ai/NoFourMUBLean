import MUB6Joint.Mixed.Group00Scalars
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Group00Scalars
open QatlibOpenQuestions.MUB6.SeedAtlas
open PublishedProjection (RowConvention)
/-- The release's outward frame estimate gives a physical contraction consumer at seed 2346. -/
theorem enclosure2346 (conv : RowConvention) : SourceEnclosure.BoundedEnclosure bound2346 conv := by
  apply SourceEnclosure.enclosure_of_frame_le bound2346 checked2346.1
  exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [NormalBasis.frameBound, bound2346])

/-- The release's outward frame estimate gives a physical contraction consumer at seed 2569. -/
theorem enclosure2569 (conv : RowConvention) : SourceEnclosure.BoundedEnclosure bound2569 conv := by
  apply SourceEnclosure.enclosure_of_frame_le bound2569 checked2569.1
  exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [NormalBasis.frameBound, bound2569])

/-- The release's outward frame estimate gives a physical contraction consumer at seed 2598. -/
theorem enclosure2598 (conv : RowConvention) : SourceEnclosure.BoundedEnclosure bound2598 conv := by
  apply SourceEnclosure.enclosure_of_frame_le bound2598 checked2598.1
  exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [NormalBasis.frameBound, bound2598])

/-- The release's outward frame estimate gives a physical contraction consumer at seed 2634. -/
theorem enclosure2634 (conv : RowConvention) : SourceEnclosure.BoundedEnclosure bound2634 conv := by
  apply SourceEnclosure.enclosure_of_frame_le bound2634 checked2634.1
  exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [NormalBasis.frameBound, bound2634])

run_cmd do
  for decl in #[``enclosure2346, ``enclosure2569, ``enclosure2598, ``enclosure2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
#print axioms enclosure2346
end MUB6Joint.MixedFourier.Group00Scalars
