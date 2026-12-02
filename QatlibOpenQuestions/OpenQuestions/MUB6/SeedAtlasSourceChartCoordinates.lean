module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Seed coordinates of the published predictor V Mθ + X Z₁ and quadratic correction X Z₂
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates
open MatchedChart GramContinuation PhysicalNormalMap ProjectedPredictor
open NormalBasis (horizontal horizontalLinear coordinate seedCell normalColumn normalCombination dephase)

abbrev SeedMatrix := Matrix (Fin 4) (Fin 4) ℝ
abbrev TangentNormal := Matrix (Fin 21) (Fin 4) ℝ
abbrev QuadraticNormal := Fin 21 → Fin 4 → Fin 4 → ℝ

noncomputable def tangentColumn (m : SeedMatrix) (a : TangentNormal) (j : Fin 4) : Phase :=
  (∑ i, m i j • coordinate (seedCell i)) + normalCombination (fun k => a k j)

noncomputable def quadraticColumn (b : QuadraticNormal) (j l : Fin 4) : Phase :=
  normalCombination (fun k => b k j l)

noncomputable def seedRead (i : Fin 4) : Phase →ₗ[ℝ] ℝ where
  toFun v := dephase v (seedCell i).1 (seedCell i).2
  map_add' := by intro A B; simp only [dephase,Matrix.add_apply]; abel
  map_smul' := by intro t A; simp only [dephase,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem read_coordinate (i j : Fin 4) : seedRead i (coordinate (seedCell j)) =
    if i = j then 1 else 0 := NormalBasis.seed_columns i j

private theorem read_combination (i : Fin 4) (z : Fin 21 → ℝ) : seedRead i (normalCombination z) = 0 := by
  change dephase (normalCombination z) _ _ = 0
  simp [NormalBasis.dephase_combination,NormalBasis.normal_seed_zero]

theorem tangent_seed (m : SeedMatrix) (a : TangentNormal) (j i : Fin 4) :
    seedRead i (tangentColumn m a j) = m i j := by
  simp [tangentColumn,map_sum,read_coordinate,read_combination]

private theorem tangent_fixed (m : SeedMatrix) (a : TangentNormal) (j : Fin 4) :
    horizontalLinear (tangentColumn m a j) = tangentColumn m a j := by
  have hv (i : Fin 4) : horizontalLinear (coordinate (seedCell i)) = coordinate (seedCell i) :=
    NormalBasis.horizontal_idempotent _
  have hn (z : Fin 21 → ℝ) : horizontalLinear (normalCombination z) = normalCombination z :=
    NormalBasis.normalCombination_fixed z
  simp only [tangentColumn,map_add,map_sum,map_smul,hv,hn]

theorem chart_zero (q : Phase) (u : Directions4) (h : Hessian4) : chart q u h 0 0 = q := by
  simp [chart,ProjectedGram.phaseAt,coordinates]

/-- The nonlinear correction leaves all four seed phases exactly affine on the whole chart. -/
theorem seed_chart (q : Phase) (m : SeedMatrix) (a : TangentNormal) (b : QuadraticNormal)
    (p : Parameters) (z : Normal) (i : Fin 4) :
    seedRead i (chart q (tangentColumn m a) (quadraticColumn b) p z) =
      seedRead i q + ∑ j, m i j * p j := by
  have hn (j : Fin 21) : seedRead i (normalColumn j) = 0 := NormalBasis.normal_seed_zero i j
  simp only [chart,ProjectedGram.phaseAt,map_add,map_smul,map_sum,tangent_seed,quadraticColumn,
    read_combination,hn,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem chart_fixed (q : Phase) (fixed : horizontal q = q) (m : SeedMatrix) (a : TangentNormal)
    (b : QuadraticNormal) (p : Parameters) (z : Normal) :
    horizontal (chart q (tangentColumn m a) (quadraticColumn b) p z) =
      chart q (tangentColumn m a) (quadraticColumn b) p z := by
  change horizontalLinear _ = _
  have hq : horizontalLinear q = q := fixed
  have hh (j l : Fin 4) : horizontalLinear (quadraticColumn b j l) = quadraticColumn b j l :=
    NormalBasis.normalCombination_fixed _
  have hsum : horizontalLinear (normalCombination (fun j => z j)) = normalCombination (fun j => z j) :=
    NormalBasis.normalCombination_fixed _
  change horizontalLinear (_ + _ + _ + normalCombination (fun j => z j)) = _
  simp only [map_add,map_smul,map_sum,hq,tangent_fixed,hh,hsum]
  rfl

#print axioms seed_chart
run_cmd do
  for n in [``tangent_seed,``seed_chart,``chart_fixed,``chart_zero] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates
