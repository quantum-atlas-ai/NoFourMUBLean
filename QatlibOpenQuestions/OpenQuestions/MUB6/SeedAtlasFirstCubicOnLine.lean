module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicBinding
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCubicDirections
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicSpectral
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The complete ordered cubic table acts on the actual diagonal four-parameter direction
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
open StoredJacobian
open QuadraticProposal (rowDifference physicalFirst physicalHessian)
open PhysicalNormalMap (Parameters)
open CubicDirections (order cube cube_entry velocity acceleration contract_coefficients)
open NormalGram (lift)
open InverseProposal (wq)

private theorem indices : ∀ a b c : Fin 4,
    firstIndex (order (a,(b,c)))=a ∧ middleIndex (order (a,(b,c)))=b ∧ lastIndex (order (a,(b,c)))=c := by
  decide +kernel

noncomputable def cubicWeight (i : Fin 30) (k : Fin 6) : ℝ :=
  if isImag i then -(midpointProduct i k).re else (midpointProduct i k).im

noncomputable def mixedWeight (i : Fin 30) (k : Fin 6) : ℝ :=
  if isImag i then -(midpointProduct i k).im else -(midpointProduct i k).re

noncomputable def mixedAt (i : Fin 30) (k : Fin 6) (a b : Fin 4) : ℝ :=
  rowDifference physicalHessian i k (pairIndex a b)

private theorem weighted_column (i : Fin 30) (k : Fin 6) (a b c : Fin 4) :
    let u := rowDifference physicalFirst i k
    let h := mixedAt i k
    realColumn i k (order (a,(b,c))) =
      mixedWeight i k*(h a b*u c+h b c*u a+h a c*u b) + cubicWeight i k*(u a*u b*u c) := by
  obtain ⟨ea,eb,ec⟩ := indices a b c
  by_cases e : isImag i=true <;> simp [realColumn,mixedAt,mixedWeight,cubicWeight,ea,eb,ec,e] <;> ring

noncomputable def sourceLineTerm (p : Parameters) (i : Fin 30) (k : Fin 6) : ℝ :=
  let P := fun a => p a
  let u := velocity P (rowDifference physicalFirst i k)
  let h := acceleration P (mixedAt i k)
  3*mixedWeight i k*h*u+cubicWeight i k*u^3

theorem contract_row_term (p : Parameters) (i : Fin 30) (k : Fin 6) :
    (∑ j, realColumn i k j*cube p j) = sourceLineTerm p i k := by
  rw [← order.sum_comp (fun j => realColumn i k j*cube p j),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,cube_entry,weighted_column]
  exact contract_coefficients (fun a => p a) (rowDifference physicalFirst i k) (mixedAt i k) _ _

noncomputable def sourceLine (p : Parameters) : EuclideanSpace ℝ (Fin 21) :=
  WithLp.toLp 2 (lift wq *ᵥ (fun i => ∑ k, sourceLineTerm p i k))

theorem source_line_action (p : Parameters) : action (cube p)=sourceLine p := by
  have rows : ((Matrix.of fun (i:Fin 30) (j:Fin 64) => ∑ k, realColumn i k j) *ᵥ (fun j => cube p j)) =
      fun i => ∑ k, sourceLineTerm p i k := by
    funext i
    change (∑ j, (∑ k, realColumn i k j)*cube p j) = _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => contract_row_term p i k
  ext i
  change ((reference : Matrix (Fin 21) (Fin 64) ℝ)*ᵥ(fun j => cube p j)) i =
    (lift wq *ᵥ (fun r => ∑ k, sourceLineTerm p r k)) i
  rw [← projected_source_tensor,←Matrix.mulVec_mulVec,rows]

/-- For an arbitrary four-parameter direction, the source midpoint, frames and projected
output all come from the released arrays; no norm bound is supplied as a hypothesis. -/
theorem physical_cubic_proposal_bound (p : Parameters) : ‖sourceLine p‖ ≤ 3*‖p‖^3 := by
  rw [←source_line_action,←CubicDirections.cube_norm]
  exact spectral_operator _

#print axioms physical_cubic_proposal_bound
run_cmd do
  for n in [``contract_row_term,``source_line_action,``physical_cubic_proposal_bound] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
