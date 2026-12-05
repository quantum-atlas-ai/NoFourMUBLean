import MUB6Joint.Mixed.SourceTubeLinear
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 64000
namespace MUB6Joint.MixedFourier.SourceTube
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.FourierTube
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

/-- The input phase has a representative in the Fourier ball within 1/50 of its actual tangent plane. -/
theorem fitted (s : Witness) (f : Fit) (orig : s.check = true) (ok : checks s f = true)
    (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ) (hw : wnorm w ≤ s.radius)
    (hn : frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal) :
    ∃ δ, IsHorizontal δ ∧ Equivalent (phaseMat Q) (phaseMat (X.PF+δ)) ∧ frob δ ≤ 7/40 ∧
      ∃ a, frob (δ-tang X.V a) ≤ 1/50 := by
  let A := perm s.rows
  let B := perm s.cols
  let Z := Q.submatrix A.symm B.symm
  let M := (winds s-N).submatrix A.symm B.symm
  let δ := hor (Z-X.PF+wind M)
  have re (H : RMat6) :
      (delta0 s H N).submatrix A.symm B.symm = hor (H.submatrix A.symm B.symm-X.PF+wind M) := by
    rw [delta0,← reorder_hor]
    congr 1
    ext i j
    simp [A,B,M,wind]
  have near := raw_bound s Q (center s) (dirs s) N w _ _ _ le_rfl
    ((frob_hor_le _).trans (tang_bound s orig w hw)) hn
  have near' : frob δ ≤ 7/40 := by
    rw [show δ = (delta0 s Q N).submatrix A.symm B.symm from (re Q).symm,reorder_norm]
    exact near.trans (margin s orig)
  have equiv := equivalent_reindexMatrix A.symm B.symm (phaseMat Q)
  refine ⟨δ,hor_isHorizontal _,equivalent_trans (show Equivalent (phaseMat Q) (phaseMat Z) from equiv)
    (equivalent_symm (FourierEnclosureGeometry.wound_equiv X.PF Z M)),near',?_⟩
  let a : Fin 4 → ℝ := fun j => (f.base j:ℝ)+∑ k, w k*(f.slope k j:ℝ)
  let T : RMat6 := (tang X.V a).submatrix A B
  let D : Fin 4 → RMat6 := fun k => dirs s k - fourierDir s (f.slope k)
  have tex : T = fourierDir s f.base + tang (fun k => fourierDir s (f.slope k)) w := by
    ext i j
    simp only [T,A,B,Matrix.add_apply,Matrix.submatrix_apply,fourierDir,a,tang,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have tanD : tang D w = tang (dirs s) w - tang (fun k => fourierDir s (f.slope k)) w := by
    simp only [D,tang,smul_sub,Finset.sum_sub_distrib]
  have noise : frob (Q-T-center (residual s f)-tang D w-wind N) ≤ s.normal := by
    rw [tex,residual_at,tanD]
    convert hn using 2
    abel
  have fit := raw_bound s (Q-T) (center (residual s f)) D N w _ _ _ (center_fit s f ok)
    (all_slopes s f ok w hw) noise
  have b : (f.baseError:ℝ)+(s.radius:ℝ)*(∑ k, (f.slopeError k:ℝ))+s.normal ≤ 1/50 := by
    have facts := ok
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at facts
    have bd := facts.2.2.2
    simpa only [total,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K := ℝ)).mpr bd)
  have back : (delta0 s (Q-T) N).submatrix A.symm B.symm = δ-tang X.V a := by
    rw [re]
    have e : (Q-T).submatrix A.symm B.symm-X.PF+wind M = (Z-X.PF+wind M)-tang X.V a := by
      ext i j
      simp only [T,Z,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.add_apply,Equiv.apply_symm_apply]
      ring
    rw [e,hor_diff,hor_fixed (X.tang_horizontal a)]
  exact ⟨a,by rw [← back,reorder_norm]; exact fit.trans b⟩

#print axioms fitted
run_cmd do
  for ax in ← Lean.collectAxioms ``fitted do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.SourceTube
