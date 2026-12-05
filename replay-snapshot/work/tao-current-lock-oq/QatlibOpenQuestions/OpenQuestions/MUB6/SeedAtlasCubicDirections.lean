module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The source cubic coefficient order 16i+4j+k and its diagonal action
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.CubicDirections

def order : Fin 4 × (Fin 4 × Fin 4) ≃ Fin 64 :=
  ((Equiv.refl (Fin 4)).prodCongr (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16)).trans finProdFinEquiv

noncomputable def cube (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 64) :=
  WithLp.toLp 2 fun l => p (order.symm l).1*p (order.symm l).2.1*p (order.symm l).2.2

theorem source_order : ∀ a b c : Fin 4, (order (a,(b,c))).val = 16*a.val+4*b.val+c.val := by
  decide +kernel

theorem cube_entry (p : EuclideanSpace ℝ (Fin 4)) (a b c : Fin 4) :
    cube p (order (a,(b,c)))=p a*p b*p c := by
  change p (order.symm (order _)).1*p (order.symm (order _)).2.1*p (order.symm (order _)).2.2=_
  rw [Equiv.symm_apply_apply]

theorem cube_norm (p : EuclideanSpace ℝ (Fin 4)) : ‖cube p‖=‖p‖^3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,show (‖p‖^3)^2=(‖p‖^2)^3 by ring,EuclideanSpace.real_norm_sq_eq]
  rw [← order.sum_comp (fun j => (cube p j)^2),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,cube_entry,mul_pow]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

def velocity (p u : Fin 4 → ℝ) : ℝ := ∑ a, u a*p a

def acceleration (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, h a b*p a*p b

set_option maxHeartbeats 1000000 in
/-- The three index placements produce exactly the factor three in 3 D²G[A,B]. -/
theorem contract_coefficients (p u : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (r s : ℝ) :
    (∑ a, ∑ b, ∑ c, (r*(h a b*u c+h b c*u a+h a c*u b) + s*(u a*u b*u c))*(p a*p b*p c)) =
      3*r*acceleration p h*velocity p u + s*(velocity p u)^3 := by
  simp only [acceleration,velocity,Fin.sum_univ_four]
  ring

#print axioms contract_coefficients
run_cmd do
  for n in [``source_order,``cube_norm,``contract_coefficients] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.CubicDirections
