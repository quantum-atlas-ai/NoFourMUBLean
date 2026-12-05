"""Bind the exported normal-Hessian coefficients to the physical center interval."""
from stage_cap2346_normal_mass_dec05 import build, emit, module, t, work

name = 'PhysicalData'
emit(name, [module + '.Data', 'MUB6Joint.PilotBox.MixedCoefficient',
            'MUB6Joint.PilotBox.TangentArithmetic2346'], '''open Matrix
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
''')

first = 'PhysicalPilot'
emit(first, [module + '.' + name, 'Lean.Util.CollectAxioms'], '''/-- The first 21 entries use the actual normal basis and central product boxes. -/
theorem entries_first (j : Fin 21) : entryMatches 0 (MixedTensor.order 21 21 (0,j)) := by
  revert j
  decide +kernel

#print axioms entries_first
run_cmd do
  for ax in ← Lean.collectAxioms ``entries_first do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
''')

checks = []
for row in range(21):
    row_name = f'PhysicalRow{row:02}'
    decl = f'entries{row}'
    checks.append((row_name, decl))
    extra_imports = [module + '.' + first] if row == 0 else []
    body = f'''/-- All product columns of the frozen box agree in output row {row}. -/
theorem {decl} (b j : Fin 21) : entryMatches {row} (MixedTensor.order 21 21 (b,j)) := by
  fin_cases b
'''
    for block in range(21):
        if row == block == 0:
            body += '  · exact entries_first j\n'
        else:
            body += '  · revert j\n    decide +kernel\n'
    emit(row_name, [module + '.' + name] + extra_imports, body)

cases = '\n'.join(f'  · exact {decl} _ _' for _, decl in checks)
emit('Physical', [module + '.Bound'] + [module + '.' + row for row, _ in checks] +
     ['Lean.Util.CollectAxioms'], '''open Matrix
open CornerOutputMatrix (action)
open Cap2346Output (normal_output)
open QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation (bilinear)
open QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets (project)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded xscale)

private theorem all_entries (i : Fin 21) (j : Fin (21*21)) : entryMatches i j := by
  obtain ⟨p, rfl⟩ := (MixedTensor.order 21 21).surjective j
  fin_cases i
''' + cases + '''

/-- The normalized target readout bounds the physical projected normal Hessian at the exact center. -/
theorem at_center (h : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i j, (box centerTables (1/2^26) i j).Mem (h i j))
    (v w : EuclideanSpace ℝ (Fin 21)) :
    ‖action normal_output (project (TangentDefect.leftMatrix inverse)
      (bilinear (fun p k => -MixedCoefficient.products h p k)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) v)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) w)))‖ ≤ 2200 * ‖v‖ * ‖w‖ := by
  have actual : project (TangentDefect.leftMatrix inverse)
      (bilinear (fun p k => -MixedCoefficient.products h p k)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) v)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) w)) =
      action (tensor h) (MixedTensor.dyad v w) := by
    apply MixedTensor.action
    intro i j k
    exact MixedCoefficient.column h inverse expanded expanded xscale xscale
      (by decide +kernel) (by decide +kernel) i j k
  rw [actual, mul_assoc, ← MixedTensor.dyad_norm]
  exact operator_bound _ (fun i j => physical_entry h inside i j (all_entries i j)) _

#print axioms at_center
run_cmd do
  for ax in ← Lean.collectAxioms ``at_center do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
''')

if __name__ == '__main__':
    build('group00-2346-normal-hessian-physical-first-block', work, [module + '.' + first], 4)
    for start in range(0, 21, 3):
        build(f'group00-2346-normal-hessian-physical-rows-{start:02}', work,
              [module + '.' + row for row, _ in checks[start:start+3]], 4)
    build('group00-2346-normal-hessian-original-physical-center', work, [module + '.Physical'], 4)
