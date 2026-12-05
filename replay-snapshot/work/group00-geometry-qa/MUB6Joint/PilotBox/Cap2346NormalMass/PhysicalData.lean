import MUB6Joint.PilotBox.Cap2346NormalMass.Data
import MUB6Joint.PilotBox.MixedCoefficient
import MUB6Joint.PilotBox.TangentArithmetic2346

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded xscale)
open MixedCoefficient (quarter)

/-- The original rational complex center intervals. -/
abbrev centerTables := MUB6Joint.PilotBox.Seed2346.tables

/-- The original fixed left inverse of the frozen Gram derivative. -/
abbrev inverse := TangentArithmetic.Seed2346.inverse

/-- The original products of two frozen normal-coordinate columns. -/
def gridProducts : ProjectedTensorBox.Products (21*21) :=
  MixedCoefficient.numerators expanded expanded

/-- Product denominator before the center and inverse scales. -/
def gridScale : ℤ := xscale*xscale

/-- The physical box's entry order and scale agree with the serialized tensor entries. -/
def entryMatches (i : Fin 21) (j : Fin (21*21)) : Prop :=
  ProjectedTensorBox.midpoint centerTables inverse gridProducts quarter i j = midpoint i j ∧
    ProjectedTensorBox.width centerTables inverse gridProducts quarter i j = width i j

instance (i : Fin 21) (j : Fin (21*21)) : Decidable (entryMatches i j) := by
  unfold entryMatches
  infer_instance

/-- The real Hessian tensor formed at the given physical central matrix. -/
noncomputable def tensor (h : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 21) (Fin (21*21)) ℝ :=
  ProjectedTensorBox.physical h inverse gridProducts quarter gridScale

/-- The tensor entry lies in the original outward box once its integer binding is checked. -/
theorem physical_entry (h : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i j, (box centerTables (1/2^26) i j).Mem (h i j))
    (i : Fin 21) (j : Fin (21*21)) (exact_entry : entryMatches i j) :
    |tensor h i j - (midpoint i j : ℝ) / (scale : ℝ)| ≤
      (width i j : ℝ) / (scale : ℝ) := by
  have entry := ProjectedTensorBox.entry_mem centerTables h inside
    TangentArithmetic.Seed2346.scaled_weights inverse gridProducts quarter gridScale
    (by decide +kernel) i j
  have scale_eq : ProjectedTensorBox.scale gridScale = scale := by decide +kernel
  rw [scale_eq, exact_entry.1, exact_entry.2] at entry
  exact entry

end MUB6Joint.PilotBox.Cap2346NormalMass
