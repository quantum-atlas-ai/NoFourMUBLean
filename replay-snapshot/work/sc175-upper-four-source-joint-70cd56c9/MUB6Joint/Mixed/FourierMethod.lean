import MUB6Joint.Mixed.Core
import MUB6Joint.FourierEnclosureGeometry
import Lean.Util.CollectAxioms

/-! A Fourier containment witness constructs the actual alternate local proof for a seed. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)

theorem canonical_phases : X.PF = F6phase := by
  ext a b
  have ix (i : I6) : X.fidx i = xidx i := by
    cases i with
    | inl a => rfl
    | inr a => exact Nat.add_comm a.val 3
  change 2*Real.pi*(((X.fidx a*X.fidx b)%6:ℕ):ℝ)/6 = Real.pi*(((xidx a*xidx b)%6:ℕ):ℝ)/3
  simp only [ix]
  ring

/-- A center and tangent bound construct the Fourier branch with no seed-specific Stage C certificate. -/
noncomputable def of_margin {P : RMat6} {U : Fin 4 → RMat6} {r n t lam : ℝ}
    (σ τ : Equiv.Perm I6) (Nc : Matrix I6 I6 ℤ) (x : XExclusion (7/40))
    (margin : frob (hor (P-X.PF.submatrix σ τ+wind Nc)) + lam*r + n ≤ 7/40)
    (tangent : ∀ w : Fin 4 → ℝ, wnorm w ≤ r → frob (tang U w) ≤ lam*r) :
    LocalMethod P U r n t lam := by
  refine .fourier x ?_
  intro w ν hw hn
  let Q := P+(tang U w+ν)
  have err : frob (Q-P-tang U w-wind 0) ≤ n := by
    have eqn : Q-P-tang U w-wind 0 = ν := by
      ext i j
      simp [Q,wind]
    rwa [eqn]
  obtain ⟨Z,N,he,hd⟩ := FourierEnclosureGeometry.phase_close σ τ Nc 0 margin (tangent w hw) err
  let δ := hor (Z-X.PF+wind N)
  refine ⟨δ,hor_isHorizontal _,hd,?_⟩
  have h := equivalent_trans he (equivalent_symm (FourierEnclosureGeometry.wound_equiv X.PF Z N))
  simpa only [← canonical_phases,δ] using h

#print axioms of_margin
run_cmd do
  for ax in ← Lean.collectAxioms ``of_margin do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
