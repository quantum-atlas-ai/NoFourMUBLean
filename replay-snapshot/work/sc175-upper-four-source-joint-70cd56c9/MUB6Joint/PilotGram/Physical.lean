import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianGeometry
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotGram.Physical
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open NormalBasis NormalGram StoredJacobian

/-- The physical rectangular derivative has full rank throughout an entrywise neighborhood of the stored phase matrix. -/
theorem frozen_gram (stored : Matrix (Fin 6) (Fin 6) ℚ)
    (data : Matrix P (Fin 6) Short) (ref : Matrix K N ℚ) (left : Matrix N K ℚ)
    (ok : ∀ p k, (data p k).check = true) (angles : ∀ p k, (data p k).angle = angle stored p k)
    (entries : ∀ i j, ref i j = linearGram (fun i k => (data (rowIndex i) k).coeff (isImag i)) i j)
    (box : good left (fun i j => 16*ref i j))
    (q : Matrix (Fin 6) (Fin 6) ℝ) (close : ∀ a b, |q a b - (stored a b : ℝ)| ≤ 1/131072) :
    let A := frozenJac q
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  have ad (p : P) (k : Fin 6) : |angle q p k - ((angle stored p k : ℚ):ℝ)| ≤ 1/32768 := by
    simp only [angle, Rat.cast_add, Rat.cast_sub]
    obtain ⟨a,b⟩ := abs_le.mp (close (rows p).1 k)
    obtain ⟨c,d⟩ := abs_le.mp (close (rows p).1 0)
    obtain ⟨e,f⟩ := abs_le.mp (close (rows p).2 k)
    obtain ⟨g,h⟩ := abs_le.mp (close (rows p).2 0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let coeff (i : K) (k : Fin 6) : ℚ := (data (rowIndex i) k).coeff (isImag i)
  let physical (i : K) (k : Fin 6) := trigWeight (isImag i) (angle q (rowIndex i) k)
  have weights (i : K) (k : Fin 6) : |(coeff i k : ℝ)-physical i k| ≤ 1/16384 := by
    have tr := (data (rowIndex i) k).sound (ok _ _) (isImag i)
    rw [angles] at tr
    have lip := (weight_lipschitz (isImag i) (angle q (rowIndex i) k)
      ((angle stored (rowIndex i) k : ℚ):ℝ)).trans (ad _ _)
    rw [abs_sub_comm]
    apply (abs_sub_le (physical i k) (trigWeight (isImag i) ((angle stored (rowIndex i) k : ℚ):ℝ)) _).trans
    change _ + _ ≤ (1:ℝ)/16384
    linarith only [lip,tr]
  set a := actualJac q
  have entry (i : K) (j : N) : |(ref i j : ℝ) - a i j| ≤ 1/4096 := by
    rw [entries,linear_cast]
    exact (linearGram_lipschitz (fun i k => (coeff i k : ℝ)) physical _ weights i j).trans (by norm_num)
  have h := gram_scaled box 16 a (by
    intro i j
    change |((16*ref i j : ℚ):ℝ)-16*a i j| ≤ 1/256
    push_cast
    rw [← mul_sub, abs_mul]
    have z := entry i j
    norm_num
    linarith only [z])
  change ((a*frozen)ᵀ*(a*frozen)).PosDef ∧ _ ∧ _
  apply gram_of_preconditioner ((aᵀ*a)⁻¹*aᵀ)
  rw [← Matrix.mul_assoc,h.2.2, Matrix.one_mul]
  exact frozen_det_ne_zero

#print axioms frozen_gram
end MUB6Joint.PilotGram.Physical
