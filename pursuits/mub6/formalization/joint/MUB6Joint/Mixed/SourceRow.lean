import MUB6Joint.Mixed.FourierChart
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- A released Fourier enclosure together with its original parameter chart and orientation. -/
structure SourceRow where
  entry : Fin 2775 × {s : Witness // s.check = true}
  theta : Fin 4 → ℚ
  frame : Matrix (Fin 4) (Fin 4) ℚ
  orient : ℤˣ
  det_ne_zero : frame.det ≠ 0

/-- Invertibility of the actual parameter map used by the real atlas. -/
theorem SourceRow.nonsingular (a : SourceRow) : IsUnit (((Rat.castHom ℝ).mapMatrix a.frame).det) := by
  rw [isUnit_iff_ne_zero, ← (Rat.castHom ℝ).map_det a.frame]
  change (a.frame.det : ℝ) ≠ 0
  exact_mod_cast a.det_ne_zero

/-- The published matched-representative C1 field on this row's entire real parameter ball. -/
def SourceRow.Matched (a : SourceRow) : Prop :=
  let s := a.entry.2.val
  let M := (Rat.castHom ℝ).mapMatrix a.frame
  let θ := fun j => (a.theta j : ℝ)
  ∀ w : Fin 4 → ℝ, wnorm w ≤ (s.radius : ℝ) →
    0 < seedR (seedOf (θ + M.mulVec w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO a.orient (seedOf (θ + M.mulVec w)) (phaseMat Q) ∧
        frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ)

/-- Construct the mixed atlas entry at this published chart once its original C1 field holds. -/
noncomputable def SourceRow.install (a : SourceRow) (x : XExclusion (7/40)) (c1 : a.Matched) :
    Mixed.SeedBallCert :=
  checked_seed _ a.entry.2.property x (fun j => (a.theta j : ℝ))
    ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

/-- The rational enclosure check already puts the chart origin in the real parameter ball. -/
theorem SourceRow.origin_radius (a : SourceRow) (x : XExclusion (7/40)) (c1 : a.Matched) :
    0 ≤ (a.install x c1).r := by
  change 0 ≤ (a.entry.2.val.radius : ℝ)
  have h := a.entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.2.1

run_cmd do
  for decl in #[``SourceRow.nonsingular, ``SourceRow.install, ``SourceRow.origin_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier
