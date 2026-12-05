module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInverseProposalGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalInverse

/-!
# The prescribed 630 dyadic weights approximate the actual canonical left inverse
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 NormalGram NormalGram.Seed0 NormalBasis StoredJacobian ExactCenterGram
open ForcedCompletion.Seed0 (actualH all_entries centerBox)

private theorem lift_at {m n : Type*} (a : Matrix m n ℚ) (i : m) (j : n) :
    lift a i j=(a i j:ℝ) := rfl

private theorem cast_sub {m n : Type*} (a b : Matrix m n ℚ) : lift (a-b)=lift a-lift b := by
  ext i j
  simp only [lift_at,Matrix.sub_apply,Rat.cast_sub]

private theorem cast_mul {m n s : Type*} [Fintype n] (a : Matrix m n ℚ) (b : Matrix n s ℚ) :
    lift (a*b)=lift a*lift b := by
  ext i j
  simp only [lift_at,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul]

private theorem cast_trans {m n : Type*} (a : Matrix m n ℚ) : lift aᵀ=(lift a)ᵀ := by
  ext i j
  rfl

private theorem op_of_entry {m n : Type*} [Fintype m] [Fintype n] (a r : Matrix m n ℝ)
    (c : ℝ) (hc : 0≤c) (bound : ∀ i j, |a i j|≤r i j) (sqsum : (∑ i, ∑ j, (r i j)^2)≤c^2) :
    Op a c := by
  intro x
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hc (length_nonneg _))).mp
  rw [square_length,mul_pow,square_length]
  calc
    _ ≤ ∑ i, (∑ j, (r i j)^2)*energy x := by
      apply Finset.sum_le_sum
      intro i _
      have q : ((a*ᵥx) i)^2 ≤ (∑ j, (a i j)^2) * energy x :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a i) x
      apply q.trans (mul_le_mul_of_nonneg_right _ (energy_nonneg x))
      apply Finset.sum_le_sum
      intro j _
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans (bound i j))] using bound i j)
    _ = (∑ i, ∑ j, (r i j)^2)*energy x := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right sqsum (energy_nonneg x)

/-- The true normal Jacobian acts on the six raw differences of the frozen physical frame. -/
theorem actual_jacobian_entry (h : H6) (i : K) (j : N) :
    normalJac h i j = ∑ k, weighted h i k*
      (frame ((rows (rowIndex i)).1,k) j-frame ((rows (rowIndex i)).2,k) j) := by
  symm
  change (∑ k, weighted h i k*(normalColumn j (rows (rowIndex i)).1 k-normalColumn j (rows (rowIndex i)).2 k))=_
  simp only [normalJac,bareJac,Matrix.of_apply,Matrix.mul_apply,frozen_row_difference,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.sum_mul,sum_variation_general]

theorem actual_jacobian_radius (h : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) : Op (normalJac h-lift aq) (301/10^6) := by
  apply op_of_entry _ (lift rq) _ (by norm_num)
  · intro i j
    have err (k : Fin 6) : |weighted h i k - ((rawBox i k).m:ℝ)|≤((rawBox i k).r:ℝ) :=
      component_mem _ (Orientation.CBox.mul_mem (box _ k) (Orientation.CBox.conj_mem (box _ k)))
    have fd (k : Fin 6) : frame ((rows (rowIndex i)).1,k) j-frame ((rows (rowIndex i)).2,k) j =
        (diffQ i k j:ℝ) := by
      rw [frame_int,frame_int,←sub_div]
      simp only [diffQ,normalDiff,Rat.cast_div,Rat.cast_intCast,Int.cast_sub]
    have center : (aq i j:ℝ)=∑ k, ((rawBox i k).m:ℝ)*(diffQ i k j:ℝ) := by
      exact_mod_cast (source_geometry i j).1
    have radii : (rq i j:ℝ)=∑ k, ((rawBox i k).r:ℝ)*|(diffQ i k j:ℝ)| := by
      exact_mod_cast (source_geometry i j).2
    have eq : (normalJac h-lift aq) i j=∑ k, (weighted h i k-((rawBox i k).m:ℝ))*(diffQ i k j:ℝ) := by
      rw [Matrix.sub_apply,actual_jacobian_entry,lift_at,center]
      simp only [fd,sub_mul,Finset.sum_sub_distrib]
    rw [eq,lift_at,radii]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (err k) (abs_nonneg _)
  · simp only [lift_at]
    exact_mod_cast source_radius

theorem dyadic_normal_residual : Op ((lift aq)ᵀ-((lift aq)ᵀ*lift aq)*lift wq) (15/10^9) := by
  have qr : aqᵀ-(aqᵀ*aq)*wq=residualQ := by rw [rational_gram,rational_normal_equation]
  rw [←cast_trans,←cast_mul,←cast_mul,←cast_sub,qr]
  apply op_of_entry _ (Matrix.of fun i j => |(residualQ i j:ℝ)|) _ (by norm_num) (fun _ _ => le_rfl)
  simp only [Matrix.of_apply,sq_abs]
  exact_mod_cast normal_equation_square

/-- The same fixed dyadics in the mixed/cubic tensor packet work for both actual root boxes. -/
theorem physical_left_weights (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (canonicalLeft (normalJac (actualH h v))-lift wq) (31/20000) := by
  have box := all_entries h v hh hv
  apply dyadic_inverse_error _ (lift aq) _ (in_source_jacobian_box _ box) _ (actual_jacobian_radius _ box)
    dyadic_normal_residual
  intro i j
  simp only [lift_at]
  exact_mod_cast midpoint_in_box i j

end QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal
