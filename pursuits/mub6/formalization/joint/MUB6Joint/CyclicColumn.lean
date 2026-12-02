import MUB6Joint.FirstBall
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CyclicSplit
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhase
import Lean.Util.CollectAxioms

/-! Soundness of the integer column sieve for every continuous perturbation of a retained seed ball. -/

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.CyclicColumn
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.StageCCyclicColumn
open QatlibOpenQuestions.MUB6.TaoPhaseGrid (integer_phase_error exactPhase embed lo)
open QatlibOpenQuestions.MUB6.SeedAtlas

private noncomputable def value (z : ℤ × ℤ) : ℂ :=
  (z.1 : ℂ) / 10^8 + ((z.2 : ℂ) / 10^8) * Complex.I

private theorem wrapped (k : ℤ) : e ((k : ℝ)/576) = exactPhase (k % 576).toNat := by
  have pos : 0 ≤ k % 576 := Int.emod_nonneg _ (by decide)
  have hz : ((k % 576).toNat : ℤ) + 576*(k/576) = k := by
    rw [Int.toNat_of_nonneg pos, Int.emod_add_mul_ediv]
  have hr : ((k % 576).toNat : ℝ) + 576*((k/576 : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast hz
  rw [show (k : ℝ)/576 = ((k % 576).toNat : ℝ)/576 + ((k/576 : ℤ) : ℝ) by linarith only [hr],
    e_add_int]
  unfold e exactPhase
  congr 1
  push_cast
  ring

private theorem entry_error (k : ℤ) : ‖e ((k : ℝ)/576) - value (entry k)‖ ≤ 2/10^8 := by
  let idx : Fin 576 := ⟨(k % 576).toNat, by omega⟩
  rw [wrapped]
  have h := integer_phase_error idx
  convert h using 2
  simp [idx, value, entry, embed, lo, QatlibOpenQuestions.MUB6.TaoPhaseGrid.unpack]

private theorem snap_error (p : ℚ) : |(p : ℝ) - (snap p : ℝ)/576| ≤ 1/1152 := by
  have h : |576*p - (snap p : ℚ)| ≤ 1/2 := abs_sub_round _
  have r := (Rat.cast_le (K := ℝ)).2 h
  push_cast at r
  obtain ⟨l,u⟩ := abs_le.mp r
  exact abs_le.mpr ⟨by linarith only [l], by linarith only [u]⟩

private theorem exp_diff (s t : ℝ) : ‖e s - e t‖ ≤ 2*Real.pi*|s-t| := by
  have eq : e s - e t = e t * (e (s-t)-1) := by rw [mul_sub_one, ← e_add]; ring_nf
  rw [eq, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le _

private theorem term_bound (k : ℤ) (p : ℚ) (v : ℝ) :
    ‖e ((k : ℝ)/576 - (p : ℝ) + v) - value (entry (k-snap p))‖ ≤
      2*Real.pi*|v| + (2*Real.pi/1152 + 2/10^8) := by
  let x := (k : ℝ)/576 - (p : ℝ) + v
  let y := ((k-snap p : ℤ) : ℝ)/576
  have dist : |x-y| ≤ |v| + 1/1152 := by
    rw [show x-y = v - ((p:ℝ)-(snap p : ℝ)/576) by dsimp [x,y]; push_cast; ring]
    exact (abs_sub _ _).trans (add_le_add (le_refl _) (snap_error p))
  have first := (exp_diff x y).trans (mul_le_mul_of_nonneg_left dist (by positivity))
  have second := entry_error (k-snap p)
  have tri := norm_sub_le_norm_sub_add_norm_sub (e x) (e y) (value (entry (k-snap p)))
  linarith only [tri,first,second]

private theorem value_sum (k : Fin 6 → ℤ) : value (code k) = ∑ j, value (entry (k j)) := by
  simp only [value, code, Int.cast_sum, Finset.sum_div, Finset.sum_add_distrib, Finset.sum_mul]

private theorem energy (z : ℤ × ℤ) :
    ‖value z‖^2 = ((z.1*z.1 + z.2*z.2 : ℤ) : ℝ) / (10^8)^2 := by
  let x : ℝ := (z.1 : ℝ)/10^8
  let y : ℝ := (z.2 : ℝ)/10^8
  have eq : value z = (x:ℂ) + (y:ℂ) * Complex.I := by
    dsimp [value,x,y]
    push_cast
    rfl
  rw [eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  dsimp [x,y]
  push_cast
  ring

private theorem mass_bound {k : Fin 6 → ℤ} (p : Fin 6 → ℚ) (v : Fin 6 → ℝ) :
    ‖(∑ j, e ((k j : ℝ)/576 - (p j : ℝ) + v j)) -
      value (code (fun j => k j - snap (p j)))‖ ≤ 2*Real.pi*(∑ j, |v j|) + 33/1000 := by
  rw [value_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun j _ => term_bound (k j) (p j) (v j)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [Real.pi_lt_d4]

/-- Any unbiased vector in the box passes the rationally checked integer band. -/
theorem pass_of_unbiased (k : Fin 6 → ℤ) (p : Fin 6 → ℚ) (v : Fin 6 → ℝ) (b : Band) (a r : ℚ)
    (ok : b.valid a r = true)
    (mass : ∑ j, |v j| ≤ 5*(a:ℝ) + Real.sqrt 6*(r:ℝ))
    (physical : ‖∑ j, e ((k j:ℝ)/576 - (p j : ℝ) + v j)‖^2 = 6) :
    b.miss (code (fun j => k j - snap (p j))) = false := by
  have good := of_decide_eq_true (show decide _ = true from ok)
  obtain ⟨_,hr,hl,low,high⟩ := good
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have root := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have sqrtLo : (2449:ℝ)/1000 ≤ Real.sqrt 6 := by nlinarith only [root, Real.sqrt_nonneg (6:ℝ)]
  have sqrtHi : Real.sqrt 6 ≤ (49:ℝ)/20 := by nlinarith only [root, Real.sqrt_nonneg (6:ℝ)]
  have piHi : 2*Real.pi ≤ (44:ℝ)/7 := by linarith only [Real.pi_lt_d4]
  have mass' := mass.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right sqrtHi hr'))
  have bound := add_le_add
    (mul_le_mul piHi mass' (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) (le_refl (33/1000:ℝ))
  have raw_eq := Real.sqrt_sq (norm_nonneg (∑ j, e ((k j:ℝ)/576 - (p j:ℝ) + v j)))
  rw [physical] at raw_eq
  let z := code (fun j => k j - snap (p j))
  have close := (abs_norm_sub_norm_le _ _).trans ((mass_bound (k := k) p v).trans bound)
  rw [← raw_eq] at close
  have lower := (Rat.cast_le (K := ℝ)).2 low
  have upper := (Rat.cast_le (K := ℝ)).2 high
  simp only [tolerance, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat] at lower upper
  obtain ⟨left,right⟩ := abs_le.mp close
  have loVal : (b.low : ℝ)/10^8 ≤ ‖value z‖ := by dsimp [z]; linarith only [lower, sqrtLo,right]
  have hiVal : ‖value z‖ ≤ (b.high : ℝ)/10^8 := by dsimp [z]; linarith only [upper,sqrtHi,left]
  have loNon : (0:ℝ) ≤ b.low := by exact_mod_cast hl
  have loSq := (sq_le_sq₀ (show 0 ≤ (b.low:ℝ)/10^8 by positivity) (norm_nonneg _)).mpr loVal
  have hiSq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hiVal)).mpr hiVal
  rw [energy] at loSq hiSq
  have bounds : (b.low:ℝ)*b.low ≤ ((z.1*z.1 + z.2*z.2:ℤ):ℝ) ∧
      ((z.1*z.1 + z.2*z.2:ℤ):ℝ) ≤ (b.high:ℝ)*b.high := by constructor <;> nlinarith only [loSq,hiSq]
  have ints : b.low*b.low ≤ z.1*z.1+z.2*z.2 ∧ z.1*z.1+z.2*z.2 ≤ b.high*b.high := by exact_mod_cast bounds
  exact decide_eq_false (not_or.mpr ⟨not_lt_of_ge ints.1,not_lt_of_ge ints.2⟩)

/-- The integer flag implies precisely the release's continuous rejection for the entire leaf. -/
theorem leaf_of_miss (P : Matrix (Fin 6) (Fin 6) ℚ) (k : Fin 6 → ℤ) (a r : ℚ)
    (b : Band) (ok : b.valid a r = true) (i : I6)
    (miss : b.miss (code (fun j => k j - snap (P j (finSumFinEquiv i)))) = true)
    (δ : RMat6) (col : colnorm δ i ≤ (r : ℝ)) :
    LeafRej (FirstSeed.convertMatrix (NormalGram.lift P)) δ
      (fun j => (k (finSumFinEquiv j) : ℝ)/576) a := by
  intro d hd dh unb
  let ix : Fin 6 ≃ I6 := (finSumFinEquiv : I6 ≃ Fin 6).symm
  let v := fun j : Fin 6 => centre d (ix j) - δ (ix j) i
  have ha : 0 ≤ a := (of_decide_eq_true (show decide _ = true from ok)).1
  have hmass := (bin_bounds (by exact_mod_cast ha) hd dh).2.1
  have hcol := (l1_col_le δ i).trans (mul_le_mul_of_nonneg_left col sqrt6_pos.le)
  have mass : ∑ j, |v j| ≤ 5*(a:ℝ) + Real.sqrt 6*(r:ℝ) := by
    calc ∑ j, |v j| = ∑ j : I6, |centre d j - δ j i| := ix.sum_comp (fun j : I6 => |centre d j - δ j i|)
         _ ≤ ∑ j, (|centre d j| + |δ j i|) := Finset.sum_le_sum fun _ _ => abs_sub _ _
         _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hmass hcol
  have eq : (∑ j : Fin 6, e ((k j : ℝ)/576 - (P j (finSumFinEquiv i) : ℝ) + v j)) =
      ∑ j : I6, star (E (FirstSeed.convertMatrix (NormalGram.lift P) + δ) j i) *
        e ((k (finSumFinEquiv j) : ℝ)/576 + centre d j) := by
    rw [← ix.sum_comp (fun j : I6 => star (E (FirstSeed.convertMatrix (NormalGram.lift P) + δ) j i) *
        e ((k (finSumFinEquiv j) : ℝ)/576 + centre d j))]
    apply Finset.sum_congr rfl
    intro j _
    simp only [E, Matrix.of_apply, Matrix.add_apply, star_e_mul_e, FirstSeed.convertMatrix,
      Matrix.submatrix_apply, NormalGram.lift, Matrix.map_apply, Rat.coe_castHom, ix,
      Equiv.apply_symm_apply, v]
    congr 1
    ring
  have h := pass_of_unbiased k (fun j => P j (finSumFinEquiv i)) v b a r ok mass (by rw [eq]; exact unb i)
  simp [miss] at h

/-- On the published first ball one successful coarse-column flag rejects the whole perturbed box. -/
theorem seed0_coarse (digits : Fin 5 → Fin 12) (i : I6)
    (miss : seed0Coarse.miss (code (fun j => coarseTicks digits j -
      snap (FirstRoundedCenter.stored j (finSumFinEquiv i)))) = true)
    (δ : RMat6) (adm : Admissible FirstBall.directions FirstRecordFrame.gridH FirstRecordFrame.gridN
      FirstRecordFrame.gridCol FirstRecordFrame.gridF δ) :
    LeafRej FirstBall.gridCenter δ (fun j => (coarseTicks digits (finSumFinEquiv j) : ℝ)/576) (1/24) := by
  have h := leaf_of_miss FirstRoundedCenter.stored (coarseTicks digits) (1/24) FirstRecordFrame.gridCol
    seed0Coarse (by decide +kernel) i miss δ (adm.2.1 i)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- A positive result of the split integer computation excludes the original continuous box. -/
theorem split_leaf (digits : Fin 5 → Fin 12)
    (flag : QatlibOpenQuestions.MUB6.Seed0CyclicSplit.reject digits = true)
    (δ : RMat6) (adm : Admissible FirstBall.directions FirstRecordFrame.gridH FirstRecordFrame.gridN
      FirstRecordFrame.gridCol FirstRecordFrame.gridF δ) :
    LeafRej FirstBall.gridCenter δ (fun j => (coarseTicks digits (finSumFinEquiv j) : ℝ)/576) (1/24) := by
  obtain ⟨i, miss⟩ := QatlibOpenQuestions.MUB6.Seed0CyclicSplit.witness digits flag
  let ix : I6 ≃ Fin 6 := finSumFinEquiv
  apply seed0_coarse digits (ix.symm i) _ δ adm
  simpa only [ix, Equiv.apply_symm_apply] using miss

#print axioms split_leaf
run_cmd do
  for ax in ← Lean.collectAxioms ``split_leaf do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.CyclicColumn
