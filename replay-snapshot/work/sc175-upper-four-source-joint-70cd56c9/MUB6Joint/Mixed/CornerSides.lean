import NoFourMUBs.SeedAtlas.Seed

set_option autoImplicit false

open Matrix Hadamard6 NoFourMUBs.Step2

noncomputable section
namespace NoFourMUBs.SeedAtlas.Mixed

/-! ### `Ψ` of a corner's sides, read off `g · K` directly -/

lemma psi_scale (B : Mat3) (r c : Fin 3 → ℂ) (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1) : psi (Matrix.of fun i j => r i * B i j * c j) = psi B := by
  rw [psi_eq, psi_eq, sideSignature_scale]
  · intro i; rw [Complex.mul_conj, hr i, Complex.ofReal_one]
  · intro j; rw [Complex.mul_conj, hc j, Complex.ofReal_one]

/-- `Ψ(B)` of the corner is `Ψ(K[I, Jᶜ])` for `K = g · K₀`, `I = σ(0,1,2)`, `Jᶜ = τ(3,4,5)` (FORMAT §4: the
dephasing does not change `Ψ`). -/
theorem psi_rightBlock_cornerMat (k : Fin 4) (σ τ : Equiv.Perm I6) {K : Mat6} (hK : Hadamard6.IsHadamard K) :
    psi (rightBlock (cornerMat k σ τ K)) = psi (Matrix.of fun i j => gfun k K (σ (.inl i)) (τ (.inr j))) := by
  set M := (gfun k K).submatrix σ τ
  have hM : EntrywiseUnit M := fun i j => (isHadamard_gfun hK k).1 _ _
  have e : rightBlock (cornerMat k σ τ K) = Matrix.of fun i j =>
      dephaseRowFactor M (.inl i) * (Matrix.of fun i j => gfun k K (σ (.inl i)) (τ (.inr j))) i j *
        dephaseColumnFactor M (.inr j) := rfl
  rw [e, psi_scale]
  · exact fun i => dephaseRowFactor_unit hM _
  · exact fun j => dephaseColumnFactor_unit hM _

/-- `Ψ(C)` of the corner is `Ψ(K[Iᶜ, J])` (`= Ψ(K[Iᶜ, J]ᵀ)`). -/
theorem psi_lowerBlock_cornerMat (k : Fin 4) (σ τ : Equiv.Perm I6) {K : Mat6} (hK : Hadamard6.IsHadamard K) :
    psi (lowerBlock (cornerMat k σ τ K)) = psi (Matrix.of fun i j => gfun k K (σ (.inr i)) (τ (.inl j))) := by
  set M := (gfun k K).submatrix σ τ
  have hM : EntrywiseUnit M := fun i j => (isHadamard_gfun hK k).1 _ _
  have e : lowerBlock (cornerMat k σ τ K) = Matrix.of fun i j =>
      dephaseRowFactor M (.inr i) * (Matrix.of fun i j => gfun k K (σ (.inr i)) (τ (.inl j))) i j *
        dephaseColumnFactor M (.inl j) := rfl
  rw [e, psi_scale]
  · exact fun i => dephaseRowFactor_unit hM _
  · exact fun j => dephaseColumnFactor_unit hM _

end NoFourMUBs.SeedAtlas.Mixed
