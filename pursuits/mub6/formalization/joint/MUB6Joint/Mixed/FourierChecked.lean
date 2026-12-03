import MUB6Joint.Mixed.FourierMethod
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse
import Lean.Util.CollectAxioms

/-! Interpret the rational containment check in the original complex phase and tangent coordinates. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)
open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

noncomputable def center (s : Witness) : RMat6 := fun i j => (s.phases (ix i) (ix j):ℝ)
noncomputable def dirs (s : Witness) (k : Fin 4) : RMat6 :=
  fun i j => (s.frame.u (ix i) (ix j) k:ℝ)/s.frame.den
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

/-- A phase matrix in the released affine enclosure has a representative in the SC175 ball. -/
theorem checked_near (s : Witness) (h : s.check = true)
    (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ (s.radius : ℝ))
    (hn : frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ)) :
    ∃ Z : RMat6, ∃ M : Matrix I6 I6 ℤ,
      Equivalent (phaseMat Q) (phaseMat Z) ∧ frob (hor (Z - X.PF + wind M)) ≤ 7/40 :=
  FourierEnclosureGeometry.phase_close (perm s.rows) (perm s.cols) (winds s) N
    (margin s h) (tang_bound s h w hw) hn

/-- Every checked source row yields the alternative local proof, at its original perturbed phase enclosure. -/
noncomputable def checked_method (s : Witness) (h : s.check = true) (x : XExclusion (7/40)) :
    LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den)
      ((s.frame.lam:ℝ)/s.frame.den) :=
  of_margin (perm s.rows) (perm s.cols) (winds s) x (margin s h) (tang_bound s h)

#print axioms checked_method
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_method do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
