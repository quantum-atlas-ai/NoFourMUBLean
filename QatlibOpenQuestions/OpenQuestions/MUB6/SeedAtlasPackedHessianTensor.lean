module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueQuadraticAction
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The true thirty-output bilinear tensor on the source's sixteen ordered pairs
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
open NormalBasis (Cell)
open NormalGram (K)
open StoredJacobian (P rowIndex isImag)
open GramVariation (Phase delta bilinear)
open ExactCenterGram (pack)
open HessianTensorTransport (order dyad)
open PhysicalNormalMap (Parameters)

def columnPhases (a : Matrix Cell (Fin 4) ℝ) (j : Fin 4) : Phase := fun i k => a (i,k) j

def scalarWeight (z : P → Fin 6 → ℂ) (i : K) (k : Fin 6) : ℝ :=
  if isImag i then (z (rowIndex i) k).im else (z (rowIndex i) k).re

theorem packed_bilinear (z : P → Fin 6 → ℂ) (A B : Phase) (i : K) :
    pack (bilinear z A B) i = ∑ k, scalarWeight z i k * delta A (rowIndex i) k * delta B (rowIndex i) k := by
  by_cases hi : isImag i = true
  · simp only [pack,bilinear,scalarWeight,hi,ite_true,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,mul_assoc]
  · simp only [pack,bilinear,scalarWeight,hi,Bool.false_eq_true,↓reduceIte,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_assoc]

noncomputable def secondTensor (z : P → Fin 6 → ℂ) (a b : Matrix Cell (Fin 4) ℝ) : Matrix K (Fin 16) ℝ :=
  fun i j => pack (bilinear z (columnPhases a (order.symm j).1) (columnPhases b (order.symm j).2)) i

private theorem along_delta (a : Matrix Cell (Fin 4) ℝ) (x : Parameters) (p : P) (k : Fin 6) :
    delta (along a x) p k = ∑ j, delta (columnPhases a j) p k*x j := by
  simp only [delta,along,phaseOf,columnPhases,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]

private theorem sum_products (c : Fin 6 → ℝ) (A B : Fin 6 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    (∑ i, ∑ j, (∑ k, c k*A k i*B k j)*(x i*x j)) =
      ∑ k, c k*(∑ i, A k i*x i)*(∑ j, B k j*x j) := by
  calc
    _ = ∑ i, ∑ k, ∑ j, c k*A k i*B k j*(x i*x j) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, c k*A k i*B k j*(x i*x j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have distribute : c k*(∑ i, A k i*x i) = ∑ i, c k*(A k i*x i) := Finset.mul_sum ..
      rw [distribute,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Matrix multiplication by the true row-major tensor is the physical real-line evaluation. -/
theorem tensor_on_line (z : P → Fin 6 → ℂ) (a b : Matrix Cell (Fin 4) ℝ) (p : Parameters) :
    secondTensor z a b *ᵥ (fun j => dyad p j) = pack (bilinear z (along a p) (along b p)) := by
  funext i
  change (∑ j, secondTensor z a b i j*dyad p j) = _
  rw [← order.sum_comp (fun j => secondTensor z a b i j*dyad p j),Fintype.sum_prod_type]
  simp only [secondTensor,Equiv.symm_apply_apply,HessianTensorTransport.dyad_order,packed_bilinear,along_delta]
  change (∑ l, ∑ j, (∑ k, scalarWeight z i k*delta (columnPhases a l) (rowIndex i) k*
    delta (columnPhases b j) (rowIndex i) k)*(p l*p j)) = _
  exact sum_products _ _ _ _

#print axioms tensor_on_line
run_cmd do
  for ax in ← Lean.collectAxioms ``tensor_on_line do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
