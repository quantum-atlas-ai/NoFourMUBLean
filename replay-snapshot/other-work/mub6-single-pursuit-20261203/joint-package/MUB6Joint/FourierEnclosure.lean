import NoFourMUBs.X.Radius0175
import MUB6Joint.FourierEnclosureGeometry
import Lean.Util.CollectAxioms

/-! Reuse the released 7/40 exclusion on a complete affine phase enclosure after permuting its Fourier center. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FourierEnclosure
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6

/-- Any Hadamard matrix in this entire source enclosure is excluded by the same proved Fourier ball. -/
theorem excludes {P Q : RMat6} {U : Fin 4 → RMat6} {w : Fin 4 → ℝ} {r n lam : ℝ}
    (s t : Equiv.Perm I6) (Nc Nq : Matrix I6 I6 ℤ)
    (margin : frob (hor (P-X.PF.submatrix s t+wind Nc)) + lam*r + n ≤ 7/40)
    (ht : frob (tang U w) ≤ lam*r) (hn : frob (Q-P-tang U w-wind Nq) ≤ n)
    (hh : IsHadamard (phaseMat Q)) : ¬ QuartetEdge (phaseMat Q) := by
  obtain ⟨Z,N,equivalent,close⟩ := FourierEnclosureGeometry.phase_close s t Nc Nq margin ht hn
  exact fun h => X.no_quartet_near_F6_r0175_phase Z N close
    (isHadamard_of_equivalent equivalent hh) (quartetEdge_of_equivalent equivalent h)

#print axioms excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierEnclosure
