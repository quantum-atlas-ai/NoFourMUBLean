module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCubicDirections
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.QuarticDirections
open CubicDirections (velocity acceleration)

def order : Fin 4 × (Fin 4 × (Fin 4 × Fin 4)) ≃ Fin 256 :=
  ((Equiv.refl (Fin 4)).prodCongr CubicDirections.order).trans finProdFinEquiv

noncomputable def quart (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 256) :=
  WithLp.toLp 2 fun l =>
    p (order.symm l).1*p (order.symm l).2.1*p (order.symm l).2.2.1*p (order.symm l).2.2.2

theorem source_order : ∀ a b c d : Fin 4, (order (a,(b,(c,d)))).val =
    64*a.val+16*b.val+4*c.val+d.val := by decide +kernel

theorem quart_entry (p : EuclideanSpace ℝ (Fin 4)) (a b c d : Fin 4) :
    quart p (order (a,(b,(c,d))))=p a*p b*p c*p d := by
  change p (order.symm (order _)).1*p (order.symm (order _)).2.1*
    p (order.symm (order _)).2.2.1*p (order.symm (order _)).2.2.2=_
  rw [Equiv.symm_apply_apply]

theorem quart_norm (p : EuclideanSpace ℝ (Fin 4)) : ‖quart p‖=‖p‖^4 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,show (‖p‖^4)^2=(‖p‖^2)^4 by ring,EuclideanSpace.real_norm_sq_eq]
  rw [←order.sum_comp (fun j => (quart p j)^2),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,quart_entry,mul_pow]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

/-- The fourth derivative polynomial in its exact 256 ordered coordinates. -/
theorem contract_coefficients (p u : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (r s : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      (r*(-u a*u b*u c*u d + h a b*h c d+h a c*h b d+h a d*h b c)-
       s*(h a b*u c*u d+h a c*u b*u d+h a d*u b*u c+
          h b c*u a*u d+h b d*u a*u c+h c d*u a*u b))*(p a*p b*p c*p d)) =
    r*(-(velocity p u)^4+3*(acceleration p h)^2)-6*s*acceleration p h*(velocity p u)^2 := by
  simp only [acceleration,velocity,Fin.sum_univ_four]
  ring

#print axioms contract_coefficients
run_cmd do
  for decl in [``source_order,``quart_entry,``quart_norm,``contract_coefficients] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.QuarticDirections
