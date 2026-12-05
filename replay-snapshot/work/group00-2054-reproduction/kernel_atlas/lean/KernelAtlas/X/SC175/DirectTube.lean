import NoFourMUBs.X.SlabTube
import KernelAtlas.X.StageC
import KernelAtlas.X.SC175.T2Data
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 64000
namespace NoFourMUBs.KernelAtlas.X.SC175.DirectTube
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.SeedAtlas NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X NoFourMUBs.X

/-- Admissible perturbation at the published center from a distance 1/50 to its Fourier tangent plane (radians). -/
theorem at_tangent {δ : RMat6} (horizontal : IsHorizontal δ) (size : frob δ ≤ 7/40)
    (fit : ∃ a, frob (δ-tang V a) ≤ 1/50) :
    ∃ Δ : RMat6, Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ := by
  have hp := Pmat_eq_Ptil (tb := tab) (by decide +kernel)
  have ht := Tmat_eq_V (tc := tcfg2) (tq := tq2) (by decide +kernel)
  rw [hp,ht]
  obtain ⟨equiv, ⟨η,ν,eqn,hw,hν⟩,hcols,hfrob⟩ := tube_displacement
    (n0 := 1/50) (n := ((2501/100000 : ℚ) : ℝ)) (rH := ((87501/500000 : ℚ) : ℝ)) (rF := ((87501/500000 : ℚ) : ℝ))
    (rcol := ((6303/50000 : ℚ) : ℝ)) frob_PF_sub_Ptil (by norm_num : (0:ℝ) ≤ 7/40)
    (by norm_num [epsX]) (by norm_num [epsX]) (by norm_num [epsX]) (by norm_num [epsX])
    (by norm_num) horizontal size fit
  have small (q b : ℚ) (pos : 0 ≤ q) (bd : q / (2*piLo) ≤ b) := le_barQ pos bd
  refine ⟨_,equiv,⟨η,ν,eqn,hw.trans ?_,hν.trans ?_⟩,fun j => (hcols j).trans ?_,hfrob.trans ?_⟩
  · exact small (87501/500000) tq2.rHbar (by decide +kernel) (by decide +kernel)
  · exact small (2501/100000) tq2.nbar (by decide +kernel) (by decide +kernel)
  · exact small (6303/50000) pq.rbar (by decide +kernel) (by decide +kernel)
  · exact small (87501/500000) pq.rFbar (by decide +kernel) (by decide +kernel)

#print axioms at_tangent
run_cmd do
  for ax in ← Lean.collectAxioms ``at_tangent do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.DirectTube
