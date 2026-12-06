import MUB6Joint.SharpRawTensor
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalInverseBound
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawLine
open SharpRawTensor (orderC orderD orderA2)
open NormalGram.Seed0 (energy length)

/-- Pull a tensor product back through the coefficient table's published ordering. -/
def tensorDir {α β γ : Type*} (order : α × β ≃ γ) (p : α → ℝ) (v : β → ℝ) (n : γ) : ℝ :=
  p (order.symm n).1 * v (order.symm n).2

theorem tensorDir_entry {α β γ : Type*} (order : α × β ≃ γ) (p : α → ℝ) (v : β → ℝ) (i : α) (j : β) :
    tensorDir order p v (order (i,j)) = p i * v j := by simp only [tensorDir,Equiv.symm_apply_apply]

theorem tensorDir_length {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (order : α × β ≃ γ) (p : α → ℝ) (v : β → ℝ) :
    length (tensorDir order p v) = length p * length v := by
  have he : energy (tensorDir order p v) = energy p * energy v := by
    unfold energy
    rw [← order.sum_comp (fun n => (tensorDir order p v n)^2),Fintype.sum_prod_type]
    simp only [tensorDir_entry,mul_pow]
    exact (Fintype.sum_mul_sum (fun i => (p i)^2) (fun j => (v j)^2)).symm
  unfold length
  rw [he]
  exact Real.sqrt_mul (show 0 ≤ energy p from Finset.sum_nonneg (fun i _ => sq_nonneg (p i))) (energy v)

def kronC (p : Fin 4 → ℝ) (v : Fin 21 → ℝ) := tensorDir orderC p v
def kronD (v q : Fin 21 → ℝ) := tensorDir orderD v q
private def outer : Fin 4 × Fin 84 ≃ Fin 336 := finProdFinEquiv
def kronA2 (p : Fin 4 → ℝ) (v : Fin 21 → ℝ) := tensorDir outer p (kronC p v)

theorem kronC_entry (p : Fin 4 → ℝ) (v : Fin 21 → ℝ) (i : Fin 4) (l : Fin 21) :
    kronC p v (orderC (i,l)) = p i * v l := tensorDir_entry orderC p v i l

theorem kronD_entry (v q : Fin 21 → ℝ) (i l : Fin 21) :
    kronD v q (orderD (i,l)) = v i * q l := tensorDir_entry orderD v q i l

theorem kronA2_entry (p : Fin 4 → ℝ) (v : Fin 21 → ℝ) (i j : Fin 4) (l : Fin 21) :
    kronA2 p v (orderA2 (i,(j,l))) = p i * p j * v l := by
  change tensorDir outer p (kronC p v) (outer (i,orderC (j,l))) = _
  rw [tensorDir_entry,kronC_entry,mul_assoc]

theorem kronC_length (p : Fin 4 → ℝ) (v : Fin 21 → ℝ) :
    length (kronC p v) = length p * length v := tensorDir_length orderC p v

theorem kronD_length (v q : Fin 21 → ℝ) :
    length (kronD v q) = length v * length q := tensorDir_length orderD v q

theorem kronA2_length (p : Fin 4 → ℝ) (v : Fin 21 → ℝ) :
    length (kronA2 p v) = length p ^ 2 * length v := by
  rw [kronA2,tensorDir_length,kronC_length,pow_two,mul_assoc]

theorem length_toEuclidean {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    length (fun i => p i) = ‖p‖ := by
  apply (sq_eq_sq₀ (NormalGram.Seed0.length_nonneg _) (norm_nonneg _)).mp
  simp only [NormalGram.Seed0.square_length, EuclideanSpace.real_norm_sq_eq, energy]

run_cmd do
  for n in [``kronC_entry,``kronD_entry,``kronA2_entry,``kronC_length,``kronD_length,``kronA2_length,``length_toEuclidean] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawLine
