import MUB6Joint.PilotBox.MixedTensor
import Mathlib.Logic.Equiv.Prod

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TensorColumns
open Matrix MixedTensor

/-- The order of a threefold tensor with the first index changing slowest. -/
def cubeIndex (n : ℕ) : Fin n × Fin n × Fin n ≃ Fin (n*(n*n)) :=
  (Equiv.prodCongr (Equiv.refl _) (order n n)).trans (order n (n*n))

/-- The order of a fourfold tensor, grouped into a pair of pairs. -/
def fourthIndex (n : ℕ) : (Fin n × Fin n) × (Fin n × Fin n) ≃ Fin ((n*n)*(n*n)) :=
  (Equiv.prodCongr (order n n) (order n n)).trans (order (n*n) (n*n))

/-- Apply the same coordinate vector at each input of a cubic form. -/
noncomputable def cube {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n*(n*n))) := dyad x (dyad x x)

/-- Apply the same coordinate vector at each input of a fourth-order form. -/
noncomputable def fourth {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin ((n*n)*(n*n))) := dyad (dyad x x) (dyad x x)

@[simp] theorem cube_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    cube x (cubeIndex n (i,j,k)) = x i * (x j * x k) := by
  change dyad x (dyad x x) (order n (n*n) (i,order n n (j,k))) = _
  rw [dyad_order, dyad_order]

@[simp] theorem fourth_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j k l : Fin n) :
    fourth x (fourthIndex n ((i,j),(k,l))) = (x i * x j) * (x k * x l) := by
  change dyad (dyad x x) (dyad x x) (order (n*n) (n*n) (order n n (i,j),order n n (k,l))) = _
  rw [dyad_order, dyad_order, dyad_order]

@[simp] theorem cube_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖cube x‖ = ‖x‖^3 := by
  simp only [cube,dyad_norm]
  ring

@[simp] theorem fourth_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖fourth x‖ = ‖x‖^4 := by
  simp only [fourth,dyad_norm]
  ring

/-- Simultaneous reindexing of the matrix columns and their input preserves the action. -/
theorem reindex {m n : ℕ} (A : Matrix (Fin 21) (Fin n) ℝ) (e : Fin m ≃ Fin n)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (same : ∀ i, x i = y (e i)) :
    Matrix.toEuclideanLin (A.submatrix id e) x = Matrix.toEuclideanLin A y := by
  apply PiLp.ext
  intro out
  change (∑ i, A out (e i)*x i) = ∑ i, A out i*y i
  simp only [same]
  exact e.sum_comp fun i => A out i*y i

/-- Lift a permutation of the three slots to the corresponding matrix column order. -/
def cubePerm (n : ℕ) (p : Equiv.Perm (Fin n × Fin n × Fin n)) : Equiv.Perm (Fin (n*(n*n))) :=
  ((cubeIndex n).symm.trans p).trans (cubeIndex n)

/-- Lift a permutation of the four slots to the corresponding matrix column order. -/
def fourthPerm (n : ℕ) (p : Equiv.Perm ((Fin n × Fin n) × (Fin n × Fin n))) :
    Equiv.Perm (Fin ((n*n)*(n*n))) :=
  ((fourthIndex n).symm.trans p).trans (fourthIndex n)

/-- Reordering the three slots of a cubic tensor leaves its action on one repeated vector unchanged. -/
theorem cube_reindex {n : ℕ} (A : Matrix (Fin 21) (Fin (n*(n*n))) ℝ)
    (p : Equiv.Perm (Fin n × Fin n × Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (invariant : ∀ i j k,
      x i*(x j*x k) = x (p (i,j,k)).1*(x (p (i,j,k)).2.1*x (p (i,j,k)).2.2)) :
    Matrix.toEuclideanLin (A.submatrix id (cubePerm n p)) (cube x) =
      Matrix.toEuclideanLin A (cube x) := by
  apply reindex
  intro i
  obtain ⟨⟨a,b,c⟩,rfl⟩ := (cubeIndex n).surjective i
  change cube x (cubeIndex n (a,b,c)) = cube x (cubeIndex n (p ((cubeIndex n).symm (cubeIndex n (a,b,c)))))
  rw [Equiv.symm_apply_apply, cube_apply]
  exact (invariant a b c).trans (cube_apply x _ _ _).symm

/-- Reordering the four slots of a fourth-order tensor leaves its action on one repeated vector unchanged. -/
theorem fourth_reindex {n : ℕ} (A : Matrix (Fin 21) (Fin ((n*n)*(n*n))) ℝ)
    (p : Equiv.Perm ((Fin n × Fin n) × (Fin n × Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (invariant : ∀ i j k l,
      (x i*x j)*(x k*x l) = (x (p ((i,j),(k,l))).1.1*x (p ((i,j),(k,l))).1.2)*
        (x (p ((i,j),(k,l))).2.1*x (p ((i,j),(k,l))).2.2)) :
    Matrix.toEuclideanLin (A.submatrix id (fourthPerm n p)) (fourth x) =
      Matrix.toEuclideanLin A (fourth x) := by
  apply reindex
  intro i
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,rfl⟩ := (fourthIndex n).surjective i
  change fourth x (fourthIndex n ((a,b),(c,d))) =
    fourth x (fourthIndex n (p ((fourthIndex n).symm (fourthIndex n ((a,b),(c,d))))))
  rw [Equiv.symm_apply_apply, fourth_apply]
  exact (invariant a b c d).trans (fourth_apply x _ _ _ _).symm

#print axioms cube_reindex
#print axioms fourth_reindex
run_cmd do
  for decl in [``cube_reindex, ``fourth_reindex] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TensorColumns
