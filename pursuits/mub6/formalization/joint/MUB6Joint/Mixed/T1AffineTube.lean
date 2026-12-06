import MUB6Joint.Mixed.EdgeXAtlas
import MUB6Joint.Mixed.CornerSides
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace NoFourMUBs.SeedAtlas.Mixed.T1AffineTube
open Matrix Hadamard6 NoFourMUBs.Step2
open NoFourMUBs.SeedAtlas.Mixed.EdgeX

/-- The target corner angles after the selected physical operation. -/
def readout (k : Fin 4) (σ τ : Equiv.Perm I6) (Q : RMat6) : Fin 4 → ℝ :=
  cornerTheta (gphase k Q) σ τ

theorem readout_add (k : Fin 4) (σ τ : Equiv.Perm I6) (X Y : RMat6) :
    readout k σ τ (X + Y) = readout k σ τ X + readout k σ τ Y := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [readout, cornerTheta, cornerD, gphase, Matrix.transpose_apply] <;> ring

/-- The four target parameters, with the cap's integer winding in radians. -/
def targetParameter (T : SeedBallCert) (k : Fin 4) (σ τ : Equiv.Perm I6)
    (N : Fin 4 → ℤ) (Q : RMat6) : Fin 4 → ℝ :=
  T.Mth⁻¹ *ᵥ (readout k σ τ Q + (2 * Real.pi) • (fun i => (N i : ℝ)) - T.theta0)

/-- Only the linear part acts on the unknown phase displacement. -/
def targetError (T : SeedBallCert) (k : Fin 4) (σ τ : Equiv.Perm I6) (ν : RMat6) :
    Fin 4 → ℝ := T.Mth⁻¹ *ᵥ readout k σ τ ν

theorem parameter_add (T : SeedBallCert) (k : Fin 4) (σ τ : Equiv.Perm I6)
    (N : Fin 4 → ℤ) (Q ν : RMat6) :
    targetParameter T k σ τ N (Q + ν) =
    targetParameter T k σ τ N Q + targetError T k σ τ ν := by
  have e : readout k σ τ (Q + ν) + (2 * Real.pi) • (fun i => (N i : ℝ)) - T.theta0 =
      (readout k σ τ Q + (2 * Real.pi) • (fun i => (N i : ℝ)) - T.theta0) + readout k σ τ ν := by
    rw [readout_add]
    abel
  simp only [targetParameter, targetError, e, Matrix.mulVec_add]

theorem target_angles (T : SeedBallCert) (k : Fin 4) (σ τ : Equiv.Perm I6)
    (N : Fin 4 → ℤ) (Q : RMat6) :
    T.θ (targetParameter T k σ τ N Q) =
      readout k σ τ Q + (2 * Real.pi) • (fun i => (N i : ℝ)) := by
  rw [SeedBallCert.θ, targetParameter, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ T.hMth, Matrix.one_mulVec]; abel

private theorem norm_four (x : Fin 4 → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 4))‖ = wnorm x := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, wnorm]

private theorem wnorm_add_le (x y : Fin 4 → ℝ) : wnorm (x + y) ≤ wnorm x + wnorm y := by
  rw [← norm_four (x+y), ← norm_four x, ← norm_four y, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The native signs are evaluated on the Hadamard representative chosen by source C1. -/
def signedCorner (T : SeedBallCert) (k : Fin 4) (σ τ : Equiv.Perm I6) (Q : RMat6) : Prop :=
  let L := cornerMat k σ τ (phaseMat Q)
  0 < osgn T.o * (psi (rightBlock L)).im ∧ 0 < -osgn T.o * (psi (lowerBlock L)).im

/-- A block-wise signature calculation before dephasing supplies the same signs. -/
theorem signed_of_submatrices (T : SeedBallCert) (k : Fin 4) (σ τ : Equiv.Perm I6)
    (Q : RMat6) (had : Hadamard6.IsHadamard (phaseMat Q))
    (right : 0 < osgn T.o * (psi (Matrix.of fun i j =>
      gfun k (phaseMat Q) (σ (.inl i)) (τ (.inr j)))).im)
    (lower : 0 < -osgn T.o * (psi (Matrix.of fun i j =>
      gfun k (phaseMat Q) (σ (.inr i)) (τ (.inl j)))).im) : signedCorner T k σ τ Q := by
  dsimp only [signedCorner]
  rw [psi_rightBlock_cornerMat k σ τ had, psi_lowerBlock_cornerMat k σ τ had]
  exact ⟨right, lower⟩

/-- A bound on the true coordinates of the source representative and its native sides
    gives the semantic T1 transfer. This also accepts a structured physical remainder. -/
theorem transfer_of_parameter_bound {σs ιr ιe : Type} (S : σs → SeedBallCert) (A : ιr → RecordCert)
    (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j l : σs) (k : Fin 4) (σ τ : Equiv.Perm I6) (N : Fin 4 → ℤ)
    (cap : Set (Fin 4 → ℝ))
    (inside : ∀ w ∈ cap, wnorm w = (S j).r → ∀ ν : RMat6, frob ν ≤ (S j).n →
      RepO (S j).o (seedOf ((S j).θ w)) (phaseMat (((S j).P + tang (S j).U w) + ν)) →
      wnorm (targetParameter (S l) k σ τ N (((S j).P + tang (S j).U w) + ν)) < (S l).r)
    (signs : ∀ w ∈ cap, wnorm w = (S j).r → ∀ ν : RMat6, frob ν ≤ (S j).n →
      Hadamard6.IsHadamard (phaseMat (((S j).P + tang (S j).U w) + ν)) →
      signedCorner (S l) k σ τ (((S j).P + tang (S j).U w) + ν))
    {w : Fin 4 → ℝ} (hit : w ∈ cap) (sphere : wnorm w = (S j).r) :
    SeedTargetEHolds S A E j (.seed (.t1 l k σ τ)) w := by
  obtain ⟨_, Q, W, rep, tube⟩ := (S j).hC1 w sphere.le
  let base := (S j).P + tang (S j).U w
  let ν := Q - (S j).P - tang (S j).U w - wind W
  have hv : frob ν ≤ (S j).n := tube
  have original : Q = (base + ν) + wind W := by dsimp [base, ν]; abel
  have same : phaseMat Q = phaseMat (base + ν) := by
    calc
      phaseMat Q = phaseMat ((base + ν) + wind W) := congrArg phaseMat original
      _ = phaseMat (base + ν) := phaseMat_add_winding _ _
  have hrep : RepO (S j).o (seedOf ((S j).θ w)) (phaseMat (base + ν)) := by
    rw [← same]
    exact rep
  have ht := inside w hit sphere ν hv hrep
  obtain ⟨right, lower⟩ := signs w hit sphere ν hv hrep.isHadamard
  refine ⟨phaseMat (base + ν), hrep, ⟨⟨targetParameter (S l) k σ τ N (base + ν), ht, ?_⟩, right, lower⟩⟩
  rw [leadingBlock_cornerMat_phaseMat, target_angles, seedOf_add_winding]; rfl

/-- A strict affine prediction on a cap and an operator bound for the entire
    source normal tube send its actual matched representative into the named T1 target. -/
theorem transfer {σs ιr ιe : Type} (S : σs → SeedBallCert) (A : ιr → RecordCert)
    (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j l : σs) (k : Fin 4) (σ τ : Equiv.Perm I6) (N : Fin 4 → ℤ)
    (cap : Set (Fin 4 → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (operator_bound : ∀ ν : RMat6, wnorm (targetError (S l) k σ τ ν) ≤ L * frob ν)
    (predictor : ∀ w ∈ cap, wnorm w = (S j).r →
      wnorm (targetParameter (S l) k σ τ N ((S j).P + tang (S j).U w)) + L * (S j).n < (S l).r)
    (signs : ∀ w ∈ cap, wnorm w = (S j).r → ∀ ν : RMat6, frob ν ≤ (S j).n →
      Hadamard6.IsHadamard (phaseMat (((S j).P + tang (S j).U w) + ν)) →
      signedCorner (S l) k σ τ (((S j).P + tang (S j).U w) + ν))
    {w : Fin 4 → ℝ} (hit : w ∈ cap) (sphere : wnorm w = (S j).r) :
    SeedTargetEHolds S A E j (.seed (.t1 l k σ τ)) w := by
  refine transfer_of_parameter_bound S A E j l k σ τ N cap ?_ signs hit sphere
  intro u hu hs ν hν _
  rw [parameter_add]
  calc
    _ ≤ _ := wnorm_add_le _ _
    _ ≤ wnorm (targetParameter (S l) k σ τ N ((S j).P + tang (S j).U u)) + L * (S j).n :=
      add_le_add (le_refl _) ((operator_bound ν).trans (mul_le_mul_of_nonneg_left hν hL))
    _ < _ := predictor u hu hs

#print axioms transfer_of_parameter_bound
#print axioms transfer
run_cmd do
  for decl in #[``readout_add, ``parameter_add, ``target_angles, ``signed_of_submatrices,
      ``transfer_of_parameter_bound, ``transfer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end NoFourMUBs.SeedAtlas.Mixed.T1AffineTube
