import MUB6Joint.Mixed.FourierGroup00Bounds
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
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

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

private def perm (p : Equiv.Perm (Fin 6)) : Equiv.Perm I6 := (ix.trans p).trans ix.symm
private def winds (s : Witness) : Matrix I6 I6 ℤ := fun i j => -s.wind (ix i) (ix j)

private theorem offset_eq (s : Witness) :
    center s-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s) =
      Matrix.of (fun i j => s.offset (ix i) (ix j)) := by
  have idx (a : Fin 6) : X.fidx (ix.symm a) = a.val := by
    have h (b : I6) : X.fidx b = (ix b).val := by
      cases b with
      | inl a => rfl
      | inr a => exact Nat.add_comm a.val 3
    rw [h,Equiv.apply_symm_apply]
  have lift_cast (a b : Fin 6) : (s.lift a b : ℝ) =
      (((s.rows a).val * (s.cols b).val % 6 : ℕ) : ℝ) + 6 * (s.wind a b : ℝ) := by
    simp only [Witness.lift, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
  ext i j
  simp [center,perm,winds,wind,X.PF,Witness.offset,lift_cast,idx]
  ring

private theorem centered_coe (y : Square ℝ) (i j : I6) :
    hor (Matrix.of (fun a b : I6 => y (ix a) (ix b))) i j = centered y (ix i) (ix j) := by
  simp only [hor, centered, Matrix.of_apply, rowMean, colMean, allMean]
  rw [ix.sum_comp (y (ix i)), ix.sum_comp (fun a => y a (ix j)),
    FourierEnclosureGeometry.sum_reindex ix ix y]

private theorem margin (s : Witness) (h : s.check = true) :
    frob (hor (center s-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s))) +
      ((s.frame.lam:ℝ)/s.frame.den)*(s.radius:ℝ)+(s.normal:ℝ) ≤ 7/40 := by
  have checked := h
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nonneg : 0 ≤ (s.budget:ℝ) := by exact_mod_cast checked.2.2.2.1
  have bound := (Real.sqrt_le_left nonneg).mpr (center_bound s h)
  have norm : frob (hor (center s-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s))) =
      Real.sqrt (∑ p : Index, (centered s.offset p.1 p.2)^2) := by
    rw [offset_eq,frob_eq_sqrt,Fintype.sum_prod_type]
    unfold sumsq
    simp only [centered_coe]
    exact congrArg Real.sqrt
      (FourierEnclosureGeometry.sum_reindex ix ix (fun a b => (centered s.offset a b)^2))
  rw [norm]
  simp only [Witness.budget,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
    Rat.cast_ofNat] at bound
  linarith

private theorem tang_bound (s : Witness) (h : s.check = true) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ (s.radius:ℝ)) :
    frob (tang (dirs s) w) ≤ ((s.frame.lam:ℝ)/s.frame.den)*(s.radius:ℝ) := by
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hF := s.frame.bounds h.1
  have ht := hF.2.2.2 w
  have entry (a j : I6) : tang (dirs s) w a j = s.frame.tangent w (ix a) (ix j) := by
    simp [tang,dirs,Frame.tangent,Matrix.sum_apply,mul_comm]
  have norm : frob (tang (dirs s) w) =
      Real.sqrt (∑ p : Index, (s.frame.tangent w p.1 p.2)^2) := by
    rw [frob_eq_sqrt,Fintype.sum_prod_type]
    unfold sumsq
    simp only [entry]
    exact congrArg Real.sqrt
      (FourierEnclosureGeometry.sum_reindex ix ix (fun a b => (s.frame.tangent w a b)^2))
  rw [norm]
  exact ht.trans (mul_le_mul_of_nonneg_left hw hF.2.1)

/-- Horizontal projection commutes with row and column permutations. -/
private theorem reorder_hor (s t : Equiv.Perm I6) (Y : RMat6) :
    hor (Y.submatrix s t) = (hor Y).submatrix s t := by
  ext i j
  simp only [hor, Matrix.of_apply, Matrix.submatrix_apply, rowMean, colMean, allMean]
  rw [Equiv.sum_comp t (Y (s i)), Equiv.sum_comp s (fun a => Y a (t j)), FourierEnclosureGeometry.sum_reindex s t Y]

/-- Permuting the two axes preserves the Frobenius norm. -/
private theorem reorder_norm (s t : Equiv.Perm I6) (Y : RMat6) : frob (Y.submatrix s t) = frob Y := by
  rw [frob_eq_sqrt, frob_eq_sqrt]
  exact congrArg Real.sqrt (FourierEnclosureGeometry.sum_reindex s t (fun i j => (Y i j)^2))


/-- The horizontal displacement measured at the chosen Fourier lift, still in the original row order. -/
private noncomputable def delta0 (s : Witness) (Q : RMat6) (N : Matrix I6 I6 ℤ) : RMat6 :=
  hor (Q-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s-N))

private theorem raw_bound (s : Witness) (Q A : RMat6) (D : Fin 4 → RMat6) (N : Matrix I6 I6 ℤ)
    (w : Fin 4 → ℝ) (b c n : ℝ)
    (hC : frob (hor (A-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s))) ≤ b)
    (hD : frob (hor (tang D w)) ≤ c)
    (hN : frob (Q-A-tang D w-wind N) ≤ n) : frob (delta0 s Q N) ≤ b+c+n := by
  let R := Q-A-tang D w-wind N
  let C := A-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s)
  have id : Q-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s-N) = (R+tang D w)+C := by
    ext i j
    simp only [R,C,wind,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Int.cast_sub]
    ring
  rw [delta0,id,hor_add,hor_add]
  have a := frob_add_le (hor R+hor (tang D w)) (hor C)
  have d := frob_add_le (hor R) (hor (tang D w))
  have r := (frob_hor_le R).trans hN
  change frob (hor C) ≤ b at hC
  linarith

private noncomputable def fourierDir (s : Witness) (x : Fin 4 → ℚ) : RMat6 :=
  (tang X.V (fun k => (x k : ℝ))).submatrix (perm s.rows) (perm s.cols)

private theorem axis_at (k : Fin 4) (i j : I6) :
    ((axis k (ix i) (ix j) : ℚ) : ℝ) = X.V k i j := by
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [axis,X.V,X.vz,X.sg,X.al,X.be,ix,finSumFinEquiv]

private theorem linear_at (s : Witness) (v : Fin 4 → ℚ) (i j : I6) :
    (linear s v (ix i) (ix j) : ℝ) = fourierDir s v i j := by
  have h (p : Equiv.Perm (Fin 6)) (a : I6) : ix (perm p a) = p (ix a) := by simp [perm]
  simp only [linear,Rat.cast_sum,Rat.cast_mul,fourierDir,Matrix.submatrix_apply,X.tang_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [← h s.rows i,← h s.cols j,axis_at]

private theorem residual_at (s : Witness) (f : Fit) :
    center (residual s f) = center s - fourierDir s f.base := by
  ext a b
  change ((s.phases (ix a) (ix b) - linear s f.base (ix a) (ix b) : ℚ) : ℝ) =
    (s.phases (ix a) (ix b) : ℝ) - fourierDir s f.base a b
  rw [Rat.cast_sub, linear_at]

private theorem hor_scale (v : ℝ) (Z : RMat6) : hor (v • Z) = v • hor Z := by
  ext i j
  simp only [hor_apply,Matrix.smul_apply,smul_eq_mul,rowMean,colMean,allMean,← Finset.mul_sum]
  ring

private theorem hor_sum {ι : Type*} (S : Finset ι) (z : ι → RMat6) :
    hor (∑ i ∈ S, z i) = ∑ i ∈ S, hor (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext i j; simp [hor_apply,rowMean,colMean,allMean]
  | insert i S hi ih => simp only [Finset.sum_insert hi, hor_add, ih]

private theorem norm_sum {ι : Type*} (S : Finset ι) (z : ι → RMat6) :
    frob (∑ i ∈ S, z i) ≤ ∑ i ∈ S, frob (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frob_eq_sqrt,sumsq]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (frob_add_le _ _).trans (add_le_add le_rfl ih)

private theorem center_fit (s : Witness) (f : Fit) (ok : checks s f = true) :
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

private theorem slope_fit (s : Witness) (f : Fit) (ok : checks s f = true) (k : Fin 4) :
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

private theorem all_slopes (s : Witness) (f : Fit) (ok : checks s f = true) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ s.radius) :
    frob (hor (tang (fun k => dirs s k-fourierDir s (f.slope k)) w)) ≤ (s.radius:ℝ)*∑ k, (f.slopeError k:ℝ) := by
  let D := fun k => dirs s k-fourierDir s (f.slope k)
  change frob (hor (∑ k, w k • D k)) ≤ _
  rw [hor_sum,Finset.mul_sum]
  refine (norm_sum _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [hor_scale,frob_smul]
  exact mul_le_mul ((abs_le_wnorm w k).trans hw) (slope_fit s f ok k) (frob_nonneg _) ((wnorm_nonneg w).trans hw)

private theorem hor_diff (A B : RMat6) : hor (A-B) = hor A - hor B := by
  have h : hor (-B) = -hor B := by simpa only [neg_one_smul] using hor_scale (-1) B
  simp only [sub_eq_add_neg,hor_add,h]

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
    (equivalent_symm (X.equivalent_wind Z M)),near',?_⟩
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
    rw [e,hor_diff,X.hor_eq_self (X.tang_horizontal a)]
  exact ⟨a,by rw [← back,reorder_norm]; exact fit.trans b⟩
#print axioms fitted
run_cmd do
  for ax in ← Lean.collectAxioms ``fitted do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.SourceTube
