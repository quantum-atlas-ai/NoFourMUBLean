import MUB6Joint.PilotBox.CubicBinding2346.Row00
import MUB6Joint.PilotBox.CubicBinding2346.Row01
import MUB6Joint.PilotBox.CubicBinding2346.Row02
import MUB6Joint.PilotBox.CubicBinding2346.Row03
import MUB6Joint.PilotBox.CubicBinding2346.Row04
import MUB6Joint.PilotBox.CubicBinding2346.Row05
import MUB6Joint.PilotBox.CubicBinding2346.Row06
import MUB6Joint.PilotBox.CubicBinding2346.Row07
import MUB6Joint.PilotBox.CubicBinding2346.Row08
import MUB6Joint.PilotBox.CubicBinding2346.Row09
import MUB6Joint.PilotBox.CubicBinding2346.Row10
import MUB6Joint.PilotBox.CubicBinding2346.Row11
import MUB6Joint.PilotBox.CubicBinding2346.Row12
import MUB6Joint.PilotBox.CubicBinding2346.Row13
import MUB6Joint.PilotBox.CubicBinding2346.Row14
import MUB6Joint.PilotBox.CubicBinding2346.Row15
import MUB6Joint.PilotBox.CubicBinding2346.Row16
import MUB6Joint.PilotBox.CubicBinding2346.Row17
import MUB6Joint.PilotBox.CubicBinding2346.Row18
import MUB6Joint.PilotBox.CubicBinding2346.Row19
import MUB6Joint.PilotBox.CubicBinding2346.Row20

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.CubicBinding2346
open Matrix TangentArithmetic CubicPredictor TensorColumns
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open PhysicalTensorChannel (sample)
open PhysicalTensorMap (signed)
open TensorEnclosures (Term)

private theorem entries_match (i : Fin 21) (j : Fin 64) : EntryMatches i j := by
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

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - SpectralFactor.scaled ProjectedCubic2346.scale ProjectedCubic2346.midpoint i j| ≤
      (ProjectedCubic2346.width i j:ℝ)/(ProjectedCubic2346.widthScale:ℝ) := by
  have enclosure := TensorEnclosures.checked_entry H src B inside TangentArithmetic.Seed2346.scaled_weights
    terms domain (dm*dp) ProjectedCubic2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (ProjectedCubic2346.midpoint i j) (ProjectedCubic2346.width i j)
    (entries_match i j).1 (entries_match i j).2
  have actual : TensorEnclosures.combined H B terms = CubicPredictor.combined H B u q du dq := by
    simp [TensorEnclosures.combined,Fin.sum_univ_succ,terms,Term.physical_reindex,combined,mixedTerm,pureTerm,
      mixedMatrix,pureMatrix, add_assoc]
  rw [actual] at enclosure
  exact enclosure

/-- Apply the certified box to the physical third derivative along the original quadratic chart. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix B) (centerProducts H)
      (delta (horizontalDirection u du p))
      (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 3 0‖ ≤
    ((12968427 / 32768) + (1 / 16384) : ℝ) * ‖p‖^3 := by
  rw [CubicPredictor.action H B u q du dq (by decide +kernel) (by decide +kernel)]
  rw [← TensorColumns.cube_norm p]
  exact ProjectedCubic2346.operator_bound _ (interval H inside) (TensorColumns.cube p)

#print axioms interval
#print axioms jet_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``jet_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CubicBinding2346
