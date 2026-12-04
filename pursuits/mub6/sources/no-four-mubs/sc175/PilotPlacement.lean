import NoFourMUBs.X.SlabDisplacement
import KernelAtlas.X.StageC
import KernelAtlas.X.SC175.Sigma
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PilotPlacement
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.SeedAtlas NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X NoFourMUBs.X

noncomputable def rads : XRadii where
  rH := ((87501 : ℚ) / 500000)
  n := ((2501 : ℚ) / 100000)
  rcol := ((6303 : ℚ) / 50000)
  rF := ((87501 : ℚ) / 500000)

noncomputable def rhoq : ℚ := ((175001 : ℚ) / 1000000)

/-- Centre `P̃`, frame `V`, the radii under the bars, `K̄`, and the scalar conditions at `ρ`. -/
theorem hx : xB tab tcfg2 tq2 pq rads rhoq sigmaq e0q j1q = true := by decide +kernel

/-- Transfer the exact Return X center and its original numeric bounds to an actual admissible displacement. -/
private theorem place_from_checks {tb tbN : Tab} {tc : TCfg} {tq : TParQ} {pq : ParQ} {R : XRadii} {ρ σ e0 j1 : ℚ} {S : SigQ}
    (hx : xB tb tc tq pq R ρ σ e0 j1 = true) (hN : tbN.PqL = tb.PqL)
    (hS : sigmaOK tbN (frameOf tc tq) S σ = true) (he : e0OK tbN e0 = true) (hj : j1OK tbN (frameOf tc tq) j1 = true)
    {δ : RMat6} (hδ : IsHorizontal δ) (hδρ : frob δ ≤ ρ) (hH : Hadamard6.IsHadamard (phaseMat (PF + δ))) :
    ∃ Δ : RMat6, Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Pmat tb.pq + Δ)) ∧
      Admissible (Tmat tc tq) tq.rHbar tq.nbar pq.rbar pq.rFbar Δ := by
  simp only [xB, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hf⟩, hn0⟩, hrc0⟩, hrH0⟩, hrF0⟩, hrH⟩, hn⟩, hr⟩, hrF⟩, hK0⟩, hK⟩, hσ0⟩, hρ0⟩,
    hj0⟩, he0⟩, hρH⟩, hρF⟩, hnb⟩, hcol⟩, hcn⟩ := hx
  have hPq : Pmat tbN.pq = Pmat tb.pq := by funext j i; simp only [Pmat, Tab.pq, hN]
  have hP := Pmat_eq_Ptil hc
  have hT := Tmat_eq_V hf
  let Δ := (1/(2*Real.pi)) • hor (PF+δ-Ptil)
  have placed : Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Ptil + Δ)) ∧
      Admissible V ((R.rH:ℝ)/(2*Real.pi)) ((R.n:ℝ)/(2*Real.pi)) ((R.rcol:ℝ)/(2*Real.pi)) ((R.rF:ℝ)/(2*Real.pi)) Δ := by
    have hs2 := sqrt2_le_s2hi
    have hρε : (0 : ℝ) ≤ (ρ : ℝ) + epsX := by
      have : (0 : ℚ) ≤ ρ + epsX := by unfold epsX; positivity
      exact_mod_cast this
    refine admissible_displacement (ε := epsX) (σ := σ) (e0 := e0) (j1 := j1) frob_PF_sub_Ptil
      (fun ν hν horth => ?_) ?_ (fun w => ?_) (by exact_mod_cast hσ0) (by exact_mod_cast hρ0)
      (by exact_mod_cast hj0) (by exact_mod_cast hρH) (by exact_mod_cast hρF) ?_ (by exact_mod_cast hcol)
      (by exact_mod_cast hcn) hδ hδρ hH
    · rw [← hP, ← hPq]; exact sigma_sound hS ν hν (by rw [toR_eq_V hf]; exact horth)
    · rw [← hP, ← hPq]; exact e0_sound he
    · rw [← hP, ← hPq]
      have := j1_sound hj w
      rw [toR_eq_V hf] at this
      exact this
    · have h1 : ((e0 + j1 * (ρ + epsX) + s2hi * (ρ + epsX) ^ 2 : ℚ) : ℝ) ≤ ((σ * R.n : ℚ) : ℝ) := by
        exact_mod_cast hnb
      push_cast at h1
      have h2 : Real.sqrt 2 * ((ρ : ℝ) + epsX) ^ 2 ≤ (s2hi : ℝ) * ((ρ : ℝ) + epsX) ^ 2 :=
        mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
      linarith
  rw [hP,hT]
  obtain ⟨equiv, ⟨η,ν,eqn,hw,hν⟩,hcols,hfrob⟩ := placed
  exact ⟨Δ,equiv,⟨η,ν,eqn,hw.trans (le_barQ hrH0 hrH),hν.trans (le_barQ hn0 hn)⟩,
    fun k => (hcols k).trans (le_barQ hrc0 hr), hfrob.trans (le_barQ hrF0 hrF)⟩

/-- The original SC175 center and parameters apply to every Hadamard displacement in the Fourier radius 7/40. -/
theorem at_radius {δ : RMat6} (horδ : IsHorizontal δ) (near : frob δ ≤ 7/40)
    (had : Hadamard6.IsHadamard (phaseMat (PF+δ))) :
    ∃ Δ : RMat6, Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ :=
  place_from_checks (tbN := tabN) hx rfl sigmaOK_ e0OK_ j1OK_ horδ
    (near.trans (by norm_num [rhoq] : (7/40:ℝ) ≤ (rhoq:ℝ))) had

#print axioms at_radius
run_cmd do
  for ax in ← Lean.collectAxioms ``at_radius do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PilotPlacement
