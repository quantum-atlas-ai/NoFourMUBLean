module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRowPairs
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasisData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGram
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coarse certified trigonometry and the derivative in the released free coordinates
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian

open NormalGram Trig

/-- Raised from the stored horizontal phases to the release's dephased gauge.
Terms on the first row cancel in a difference of two row phases. -/
def angle {R : Type*} [AddGroup R] (q : Matrix I6 I6 R) (p : P) (k : I6) : R :=
  q (rows p).1 k-q (rows p).1 0-q (rows p).2 k+q (rows p).2 0

structure Short where
  angle : ℚ
  first : Point
  last : Point
  coarse : Point

def shortD : ℤ := 2^84

def Short.check (s : Short) : Bool :=
  initial shortD s.first (s.angle/2^16) (1/2^48) && computes shortD 16 s.first s.last &&
  decide (|s.last.C shortD-s.coarse.C 65536|≤1/65536 ∧ |s.last.S shortD-s.coarse.S 65536|≤1/65536)

def Short.coeff (s : Short) (imag : Bool) : ℚ :=
  if imag then s.coarse.C 65536 else -s.coarse.S 65536

noncomputable def trigWeight (imag : Bool) (z : ℝ) : ℝ := if imag then Real.cos z else -Real.sin z

theorem Short.sound (s : Short) (hs : s.check=true) (imag : Bool) :
    |trigWeight imag (s.angle:ℝ) - (s.coeff imag:ℝ)| ≤ 1/32768 := by
  simp only [Short.check,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨hi,hc⟩,ac,as'⟩ := hs
  have ht := computes_sound (d:=shortD) (by norm_num [shortD]) hc _ _ (initial_sound hi)
  have xe : 2^(16:ℕ)*((s.angle/2^16:ℚ):ℝ) = s.angle := by push_cast; ring
  have ee : (4:ℝ)^(16:ℕ)*((1/2^48:ℚ):ℝ) = 1/65536 := by norm_num
  rw [xe,ee] at ht
  obtain ⟨cc,ss⟩ := ht
  have hc' := (Rat.cast_le (K:=ℝ)).mpr ac
  have hs' := (Rat.cast_le (K:=ℝ)).mpr as'
  push_cast at hc' hs'
  have hp : 0 ≤ (2:ℝ)/(shortD:ℝ) := by norm_num [shortD]
  cases imag
  · simp only [trigWeight,Short.coeff,Bool.false_eq_true,ite_false,Rat.cast_neg,neg_sub_neg,abs_sub_comm]
    have tr := abs_sub_le (Real.sin (s.angle:ℝ)) (s.last.S shortD:ℝ) (s.coarse.S 65536:ℝ)
    linarith only [tr,ss,hp,hs']
  · simp only [trigWeight,Short.coeff,ite_true]
    have tr := abs_sub_le (Real.cos (s.angle:ℝ)) (s.last.C shortD:ℝ) (s.coarse.C 65536:ℝ)
    linarith only [tr,cc,hp,hc']

theorem weight_lipschitz (b : Bool) (x y : ℝ) :
    |trigWeight b x-trigWeight b y| ≤ |x-y| := by
  cases b
  · change |-Real.sin x - -Real.sin y| ≤ |x-y|
    rw [neg_sub_neg,abs_sub_comm (Real.sin y)]
    exact Real.abs_sin_sub_sin_le x y
  · exact Real.abs_cos_sub_cos_le x y

/-- The release's real Jacobian times the unfrozen horizontal free-coordinate basis.
A row-difference kills column means; removing the row mean leaves the average over six terms. -/
def linearGram {R : Type*} [Field R] (coef : K → I6 → R) (i : K) (j : N) : R :=
  let u := coef i (NormalBasis.freeCell j).2.succ - (∑ k, coef i k)/6
  (if (rows (rowIndex i)).1 = (NormalBasis.freeCell j).1.succ then u else 0) -
  (if (rows (rowIndex i)).2 = (NormalBasis.freeCell j).1.succ then u else 0)

noncomputable def actualJac (q : Matrix I6 I6 ℝ) : Matrix K N ℝ :=
  linearGram fun i k => trigWeight (isImag i) (angle q (rowIndex i) k)

theorem linear_cast (v : K → I6 → ℚ) (i : K) (j : N) :
    ((linearGram v i j : ℚ) : ℝ) = linearGram (fun u k => (v u k : ℝ)) i j := by
  unfold linearGram
  split_ifs <;> push_cast <;> rfl

private theorem angle_diff (q : Matrix I6 I6 ℝ) (s : Matrix I6 I6 ℚ)
    (h : ∀ i j, |q i j-(s i j:ℝ)|≤1/16384) (p : P) (k : I6) :
    |angle q p k - ((angle s p k : ℚ) : ℝ)|≤1/4096 := by
  simp only [angle,Rat.cast_add,Rat.cast_sub]
  obtain ⟨h1,h2⟩ := abs_le.mp (h (rows p).1 k)
  obtain ⟨h3,h4⟩ := abs_le.mp (h (rows p).1 0)
  obtain ⟨h5,h6⟩ := abs_le.mp (h (rows p).2 k)
  obtain ⟨h7,h8⟩ := abs_le.mp (h (rows p).2 0)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem linearGram_lipschitz (v w : K → I6 → ℝ) (e : ℝ) (h : ∀ i k, |v i k-w i k|≤e) (i : K) (j : N) :
    |linearGram v i j-linearGram w i j|≤4*e := by
  have bound : |(∑ k, v i k)-(∑ k, w i k)|≤6*e := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, |v i k-w i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : I6, e := Finset.sum_le_sum (fun k _ => h i k)
      _ = _ := by norm_num
  have v0 := abs_le.mp (h i (NormalBasis.freeCell j).2.succ)
  have s0 := abs_le.mp bound
  have he := (abs_nonneg _).trans (h i 0)
  unfold linearGram
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem linear_diff (v w : K → I6 → ℝ) (h : ∀ i k, |v i k-w i k|≤1/1024) (i : K) (j : N) :
    |linearGram v i j-linearGram w i j|≤1/256 := by
  have b := linearGram_lipschitz v w (1/1024) h i j
  linarith only [b]

/-- Every list of real Gram coefficients in the checked component boxes supplies a
rectangular Jacobian accepted by the same rational rank criterion. -/
theorem entry_box_of_coefficients (ref : Matrix K N ℚ) (r : K → I6 → ℚ) (v : K → I6 → ℝ)
    (binding : ∀ i j, ref i j=linearGram r i j)
    (close : ∀ i k, |(r i k:ℝ)-v i k|≤1/1024) :
    ∀ i j, |lift ref i j-linearGram v i j|≤1/256 := by
  intro i j
  change |(ref i j:ℝ)-linearGram v i j|≤1/256
  rw [binding,linear_cast]
  exact linear_diff _ _ close i j

/-- An arbitrary real phase matrix in the explicit closed neighborhood has its
full normal Jacobian in the component box tested by Gershgorin. -/
theorem actual_entries (stored : Matrix I6 I6 ℚ) (data : Matrix P I6 Short) (ref : Matrix K N ℚ)
    (ok : ∀ p k, (data p k).check=true) (angles : ∀ p k, (data p k).angle=angle stored p k)
    (coeff : ∀ i j, ref i j=linearGram (fun i k => (data (rowIndex i) k).coeff (isImag i)) i j)
    (q : Matrix I6 I6 ℝ) (hq : ∀ i j, |q i j-(stored i j:ℝ)|≤1/16384) :
    ∀ i j, |lift ref i j-actualJac q i j|≤1/256 := by
  intro i j
  change |(ref i j:ℝ)-linearGram (fun u k => trigWeight (isImag u) (angle q (rowIndex u) k)) i j|≤1/256
  rw [coeff, linear_cast]
  apply linear_diff
  intro u k
  have tr := (data (rowIndex u) k).sound (ok _ _) (isImag u)
  rw [angles] at tr
  have lip := (weight_lipschitz (isImag u) (angle q (rowIndex u) k) ((angle stored (rowIndex u) k : ℚ) : ℝ)).trans
    (angle_diff q stored hq _ _)
  have z := abs_sub_le (trigWeight (isImag u) (angle q (rowIndex u) k))
    (trigWeight (isImag u) ((angle stored (rowIndex u) k : ℚ) : ℝ))
    ((data (rowIndex u) k).coeff (isImag u):ℝ)
  rw [abs_sub_comm]
  linarith only [lip,tr,z]

end QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian
