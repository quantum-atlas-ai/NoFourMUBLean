import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical00
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical01
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical02
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical03
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical04
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical05
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical06
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical07
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical08
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical09
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical10
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical11
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical12
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical13
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical14
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical15
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical16
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical17
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical18
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical19
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical20
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical21
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical22
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical23
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical24
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical25
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical26
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical27
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical28
import MUB6Joint.PilotBox.FactoredExactCubic2346.Physical29
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected00
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected01
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected02
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected03
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected04
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected05
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected06
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected07
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected08
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected09
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected10
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected11
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected12
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected13
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected14
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected15
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected16
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected17
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected18
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected19
import MUB6Joint.PilotBox.FactoredExactCubic2346.Projected20
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.FactoredExactCubic2346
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


private theorem channels (i : Fin 30) (j : Fin 64) : channelMatch i j := by
  fin_cases i
  · exact physical00 j
  · exact physical01 j
  · exact physical02 j
  · exact physical03 j
  · exact physical04 j
  · exact physical05 j
  · exact physical06 j
  · exact physical07 j
  · exact physical08 j
  · exact physical09 j
  · exact physical10 j
  · exact physical11 j
  · exact physical12 j
  · exact physical13 j
  · exact physical14 j
  · exact physical15 j
  · exact physical16 j
  · exact physical17 j
  · exact physical18 j
  · exact physical19 j
  · exact physical20 j
  · exact physical21 j
  · exact physical22 j
  · exact physical23 j
  · exact physical24 j
  · exact physical25 j
  · exact physical26 j
  · exact physical27 j
  · exact physical28 j
  · exact physical29 j

private theorem projected_check (i : Fin 21) (j : Fin 64) : projectedMatch i j := by
  fin_cases i
  · exact projected00 j
  · exact projected01 j
  · exact projected02 j
  · exact projected03 j
  · exact projected04 j
  · exact projected05 j
  · exact projected06 j
  · exact projected07 j
  · exact projected08 j
  · exact projected09 j
  · exact projected10 j
  · exact projected11 j
  · exact projected12 j
  · exact projected13 j
  · exact projected14 j
  · exact projected15 j
  · exact projected16 j
  · exact projected17 j
  · exact projected18 j
  · exact projected19 j
  · exact projected20 j

private theorem entries_match (i : Fin 21) (j : Fin 64) :
    (∑ t, ProjectedTensorBox.midpoint src B (terms t).products (terms t).sample i j * factors t) *
      ProjectedCubic2346.scale = ProjectedCubic2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src B (terms t).products (terms t).sample i j * factors t) *
      ProjectedCubic2346.scale = ProjectedCubic2346.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - SpectralFactor.scaled ProjectedCubic2346.scale ProjectedCubic2346.midpoint i j| ≤
      (ProjectedCubic2346.width i j:ℝ)/(ProjectedCubic2346.widthScale:ℝ) := by
  have enclosure := TensorEnclosures.checked_entry H src B inside TangentArithmetic.Seed2346.scaled_weights
    terms domain common ProjectedCubic2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (ProjectedCubic2346.midpoint i j) (ProjectedCubic2346.width i j)
    (entries_match i j).1 (entries_match i j).2
  have actual : TensorEnclosures.combined H B terms = CubicPredictor.combined H B u q du dq := by
    simp [TensorEnclosures.combined,Fin.sum_univ_succ,terms,tensors,Term.physical_reindex,combined,mixedTerm,pureTerm,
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

end MUB6Joint.PilotBox.FactoredExactCubic2346
