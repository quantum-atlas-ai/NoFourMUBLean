import NoFourMUBs.X.Frame
import MUB6Joint.Mixed.FourierNorms
import MUB6Joint.Mixed.SourceTubeHorizontal
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 64000
namespace MUB6Joint.MixedFourier.SourceTube
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.FourierTube
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

noncomputable def fourierDir (s : Witness) (x : Fin 4 → ℚ) : RMat6 :=
  (tang X.V (fun k => (x k : ℝ))).submatrix (perm s.rows) (perm s.cols)

private theorem axis_rat : ∀ (k : Fin 4) (i j : I6),
    axis k (ix i) (ix j) = (X.vz k i j : ℚ) / 6 := by
  decide +kernel

private theorem axis_at (k : Fin 4) (i j : I6) :
    ((axis k (ix i) (ix j) : ℚ) : ℝ) = X.V k i j := by
  rw [axis_rat]
  simp only [X.V, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]

theorem linear_at (s : Witness) (v : Fin 4 → ℚ) (i j : I6) :
    (linear s v (ix i) (ix j) : ℝ) = fourierDir s v i j := by
  have h (p : Equiv.Perm (Fin 6)) (a : I6) : ix (perm p a) = p (ix a) := by simp [perm]
  simp only [linear,Rat.cast_sum,Rat.cast_mul,fourierDir,Matrix.submatrix_apply,X.tang_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [← h s.rows i,← h s.cols j,axis_at]

theorem residual_at (s : Witness) (f : Fit) :
    center (residual s f) = center s - fourierDir s f.base := by
  ext a b
  change ((s.phases (ix a) (ix b) - linear s f.base (ix a) (ix b) : ℚ) : ℝ) =
    (s.phases (ix a) (ix b) : ℝ) - fourierDir s f.base a b
  rw [Rat.cast_sub, linear_at]

theorem center_fit (s : Witness) (f : Fit) (ok : checks s f = true) :
    frob (hor (center (residual s f)-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s))) ≤ f.baseError := by
  have h := ok
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb : (0 : ℝ) ≤ f.baseError := by exact_mod_cast h.2.1
  change frob (hor (center (residual s f)-X.PF.submatrix (perm (residual s f).rows)
    (perm (residual s f).cols)+wind (winds (residual s f)))) ≤ f.baseError
  rw [offset_eq, frob_eq_sqrt]
  apply (Real.sqrt_le_left hb).mpr
  simp only [sumsq,centered_coe]
  rw [FourierEnclosureGeometry.sum_reindex ix ix
    (fun a b => (centered (FourierTube.residual s f).offset a b)^2)]
  simpa only [Fintype.sum_prod_type] using center_sq s f ok

theorem slope_fit (s : Witness) (f : Fit) (ok : checks s f = true) (k : Fin 4) :
    frob (hor (dirs s k-fourierDir s (f.slope k))) ≤ f.slopeError k := by
  have facts := ok
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at facts
  have signs := facts.2.2.1 k
  have nz : (0:ℝ) ≤ f.slopeError k := by exact_mod_cast signs.1
  let g : Square ℚ := fun i j => (s.frame.u i j k : ℚ)/s.frame.den - linear s (f.slope k) i j
  have mat : dirs s k-fourierDir s (f.slope k) = Matrix.of (fun i j : I6 => (g (ix i) (ix j):ℝ)) := by
    ext i j
    simp only [g,Matrix.sub_apply,dirs,Matrix.of_apply,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,linear_at]
  have cent (i j : Fin 6) : centered (fun a b => (g a b:ℝ)) i j = (slopeGap s f k i j:ℝ) := by
    simp [slopeGap,centered,g]
  rw [mat,frob_eq_sqrt]
  apply (Real.sqrt_le_left nz).mpr
  have entry (a b : I6) : hor (Matrix.of (fun i j : I6 => (g (ix i) (ix j):ℝ))) a b =
      (slopeGap s f k (ix a) (ix b):ℝ) :=
    (centered_coe (fun i j => (g i j:ℝ)) a b).trans (cent _ _)
  simp only [sumsq,entry]
  rw [FourierEnclosureGeometry.sum_reindex ix ix (fun a b => (slopeGap s f k a b : ℝ)^2)]
  simpa only [Fintype.sum_prod_type] using slope_sq s f ok k

theorem all_slopes (s : Witness) (f : Fit) (ok : checks s f = true) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ s.radius) :
    frob (hor (tang (fun k => dirs s k-fourierDir s (f.slope k)) w)) ≤ (s.radius:ℝ)*∑ k, (f.slopeError k:ℝ) := by
  let D := fun k => dirs s k-fourierDir s (f.slope k)
  change frob (hor (∑ k, w k • D k)) ≤ _
  rw [hor_sum,Finset.mul_sum]
  refine (norm_sum _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [hor_scale,frob_smul]
  exact mul_le_mul ((abs_le_wnorm w k).trans hw) (slope_fit s f ok k) (frob_nonneg _) ((wnorm_nonneg w).trans hw)

end MUB6Joint.MixedFourier.SourceTube
