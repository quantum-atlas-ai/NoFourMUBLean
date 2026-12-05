import NoFourMUBs.X.Center
import NoFourMUBs.SeedAtlas.Cert
import NoFourMUBs.Transfer
import Lean.Util.CollectAxioms

/-! Reuse the released 7/40 exclusion on a complete affine phase enclosure after permuting its Fourier center. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FourierEnclosureGeometry
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6

/-- Independent bijections of the two finite axes preserve a double sum. -/
theorem sum_reindex {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (s : A ≃ C) (t : B ≃ D) (f : C → D → ℝ) :
    (∑ i, ∑ j, f (s i) (t j)) = ∑ i, ∑ j, f i j := by
  calc _ = ∑ i, ∑ j, f (s i) j :=
         Finset.sum_congr rfl fun i _ => t.sum_comp (f (s i))
       _ = _ := s.sum_comp (fun i => ∑ j, f i j)

/-- Horizontal projection commutes with row and column permutations. -/
private theorem reorder_hor (s t : Equiv.Perm I6) (Y : RMat6) :
    hor (Y.submatrix s t) = (hor Y).submatrix s t := by
  ext i j
  simp only [hor, Matrix.of_apply, Matrix.submatrix_apply, rowMean, colMean, allMean]
  rw [Equiv.sum_comp t (Y (s i)), Equiv.sum_comp s (fun a => Y a (t j)), sum_reindex s t Y]

/-- Permuting the two axes preserves the Frobenius norm. -/
private theorem reorder_norm (s t : Equiv.Perm I6) (Y : RMat6) : frob (Y.submatrix s t) = frob Y := by
  rw [frob_eq_sqrt, frob_eq_sqrt]
  exact congrArg Real.sqrt (sum_reindex s t (fun i j => (Y i j)^2))

/-- A single reindexing and winding put every admissible representative inside the original Fourier ball. -/
theorem phase_close {P Q : RMat6} {U : Fin 4 → RMat6} {w : Fin 4 → ℝ} {r n lam : ℝ}
    (s t : Equiv.Perm I6) (Nc Nq : Matrix I6 I6 ℤ)
    (margin : frob (hor (P-X.PF.submatrix s t+wind Nc)) + lam*r + n ≤ 7/40)
    (ht : frob (tang U w) ≤ lam*r) (hn : frob (Q-P-tang U w-wind Nq) ≤ n)
    : ∃ Z : RMat6, ∃ N : Matrix I6 I6 ℤ, Equivalent (phaseMat Q) (phaseMat Z) ∧ frob (hor (Z-X.PF+wind N)) ≤ 7/40 := by
  let D := Q-P-tang U w-wind Nq
  let C := P-X.PF.submatrix s t+wind Nc
  have eqn : Q-X.PF.submatrix s t+wind (Nc-Nq) = (D+tang U w)+C := by
    ext i j
    simp only [D,C,wind,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      smul_eq_mul,Int.cast_sub]
    ring
  have bound : frob (hor (Q-X.PF.submatrix s t+wind (Nc-Nq))) ≤ 7/40 := by
    rw [eqn,hor_add,hor_add]
    have h1 := frob_add_le (hor D+hor (tang U w)) (hor C)
    have h2 := frob_add_le (hor D) (hor (tang U w))
    have h3 : frob (hor D) ≤ n := (frob_hor_le D).trans hn
    have h4 := (frob_hor_le (tang U w)).trans ht
    change frob (hor C) + lam*r + n ≤ 7/40 at margin
    linarith
  let Z := Q.submatrix s.symm t.symm
  let N := (Nc-Nq).submatrix s.symm t.symm
  have re : Z-X.PF+wind N =
      (Q-X.PF.submatrix s t+wind (Nc-Nq)).submatrix s.symm t.symm := by
    ext i j
    simp [Z,N,wind]
  have close : frob (hor (Z-X.PF+wind N)) ≤ 7/40 := by
    rw [re,reorder_hor,reorder_norm]
    exact bound
  have equivalent : Equivalent (phaseMat Q) (phaseMat Z) :=
    equivalent_reindexMatrix s.symm t.symm _
  exact ⟨Z,N,equivalent,close⟩

/-- Winding and the horizontal gauge preserve the same complex matrix class. -/
theorem wound_equiv (P Q : RMat6) (N : Matrix I6 I6 ℤ) :
    Equivalent (phaseMat (P + hor (Q - P + wind N))) (phaseMat Q) := by
  have h := phaseMat_equivalent_add_hor P (Q - P + wind N)
  rwa [show P + (Q - P + wind N) = Q + wind N by abel, wind, phaseMat_add_winding] at h

#print axioms phase_close
run_cmd do
  for decl in [``phase_close, ``wound_equiv] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierEnclosureGeometry
