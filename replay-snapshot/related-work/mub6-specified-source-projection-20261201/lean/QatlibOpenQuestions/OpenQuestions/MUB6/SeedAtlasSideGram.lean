module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterEllipsoid
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The side Gram constraints of the actual dephased seed completion
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SideGram

set_option maxHeartbeats 200000

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
open QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood
open scoped Matrix ComplexConjugate
abbrev I3 := Fin 3
abbrev M3 := Matrix I3 I3 ℂ

noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

def sidePhases (z : Space) : Matrix I3 I3 ℝ :=
  !![0,0,0; z 0,z 1,z 2; z 3,z 4,z 5]

def seedPhases (t : Fin 4 → ℝ) : Matrix I3 I3 ℝ :=
  !![0,0,0; 0,t 0,t 1; 0,t 2,t 3]

noncomputable def phaseMatrix (a : Matrix I3 I3 ℝ) : M3 := Matrix.of fun i j => cis (a i j)
noncomputable def E (t : Fin 4 → ℝ) : M3 := phaseMatrix (seedPhases t)
noncomputable def B (z : Space) : M3 := sideMatrix (phase z)
noncomputable def C (z : Space) : M3 := (B z).transpose

def lo : I3 → I3 := ![0,0,1]
def hi : I3 → I3 := ![1,2,2]

private theorem side_arg (k j : Fin 3) (z : Space) : angleRow (sideExponents k j) z =
    sidePhases z (lo k) j - sidePhases z (hi k) j := by
  fin_cases k <;> fin_cases j <;>
    simp [sideExponents,angleRow_apply,sidePhases,lo,hi,Fin.sum_univ_succ,sub_eq_add_neg]

private theorem seed_arg (k j : Fin 3) (t : Fin 4 → ℝ) : angleRow (seedExponents k j) t =
    seedPhases t (lo k) j - seedPhases t (hi k) j := by
  fin_cases k <;> fin_cases j <;>
    simp [seedExponents,angleRow_apply,seedPhases,lo,hi,Fin.sum_univ_succ,sub_eq_add_neg]

private theorem side_as_phases (z : Space) : B z = phaseMatrix (sidePhases z) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B,sideMatrix,phaseMatrix,sidePhases,phase,cis]

private theorem cis_diff (x y : ℝ) : cis x * star (cis y) = cis (x-y) := by
  rw [cis,cis,cis,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1; simp; ring

private theorem cis_re (x : ℝ) : (cis x).re=Real.cos x := by simp [cis,Complex.exp_re]
private theorem cis_im (x : ℝ) : (cis x).im=Real.sin x := by simp [cis,Complex.exp_im]

private theorem gram_entry (a : Matrix I3 I3 ℝ) (i j : Fin 3) :
    (phaseMatrix a * (phaseMatrix a)ᴴ) i j = ∑ k, cis (a i k - a j k) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact cis_diff (a i k) (a j k)

private theorem conjugate_gram (A : M3) (i j : Fin 3) :
    (A*Aᴴ) i j = star ((A*Aᴴ) j i) := by
  have h : (A*Aᴴ)ᴴ = A*Aᴴ := by simp
  exact (congrArg (fun m : M3 => m i j) h).symm

def realRow (k : I3) : Fin 6 := ⟨k.val, lt_trans k.isLt (by decide)⟩
def imagRow (k : I3) : Fin 6 := ⟨k.val+3, by omega⟩

/-- A zero of all six published real equations makes each upper off-diagonal
entry of the two Gram blocks sum to zero. -/
private theorem offdiag {t : Fin 4 → ℝ} {z : Space} (hz : equations t z=0) (k : I3) :
    (B z*(B z)ᴴ + E t*(E t)ᴴ) (lo k) (hi k) = 0 := by
  have hr := congrFun hz (realRow k)
  have hm := congrFun hz (imagRow k)
  have rlo : (realRow k).val < 3 := k.isLt
  have rhi : ¬ (imagRow k).val < 3 := by dsimp [imagRow]; omega
  have ri : pairIndex (realRow k)=k := by apply Fin.ext; exact Nat.mod_eq_of_lt k.isLt
  have ii : pairIndex (imagRow k)=k := by apply Fin.ext; simp [pairIndex,imagRow,Nat.mod_eq_of_lt k.isLt]
  simp only [equations,rlo,ite_true,ri,side_arg,seed_arg,Pi.zero_apply] at hr
  simp only [equations,rhi,ite_false,ii,side_arg,seed_arg,Pi.zero_apply] at hm
  rw [Matrix.add_apply,side_as_phases,E,gram_entry,gram_entry]
  apply Complex.ext
  · simpa [Complex.add_re,cis_re,Finset.sum_add_distrib] using hr
  · simpa [Complex.add_im,cis_im,Finset.sum_add_distrib] using hm

private theorem diagonal (a : Matrix I3 I3 ℝ) (i : I3) : (phaseMatrix a*(phaseMatrix a)ᴴ) i i=3 := by
  simp [gram_entry,cis]

private theorem assemble_gram (K : M3) (hd : ∀ i, K i i = 6)
    (up : ∀ k : I3, K (lo k) (hi k) = 0) (down : ∀ k : I3, K (hi k) (lo k) = 0) :
    K = (6:ℂ) • (1:M3) := by
  ext i j : 1
  fin_cases i <;> fin_cases j
  all_goals norm_num [Matrix.smul_apply, Matrix.one_apply]
  · exact hd 0
  · exact up 0
  · exact up 1
  · exact down 0
  · exact hd 1
  · exact up 2
  · exact down 1
  · exact down 2
  · exact hd 2

/-- The horizontal candidate matches the original seed Gram. -/
theorem horizontal_gram {t : Fin 4 → ℝ} {z : Space} (hz : equations t z=0) :
    B z*(B z)ᴴ + E t*(E t)ᴴ = (6:ℂ) • (1:M3) := by
  have hback (k : I3) : (B z*(B z)ᴴ + E t*(E t)ᴴ) (hi k) (lo k) = 0 := by
    have h := congrArg star (offdiag hz k)
    simp only [Matrix.add_apply,star_add,star_zero] at h
    rw [← conjugate_gram (B z) (hi k) (lo k),← conjugate_gram (E t) (hi k) (lo k)] at h
    exact h
  have hd (i : I3) : (B z*(B z)ᴴ + E t*(E t)ᴴ) i i=6 := by
    rw [Matrix.add_apply,side_as_phases,E,diagonal,diagonal]; norm_num
  exact assemble_gram _ hd (offdiag hz) hback

private theorem transpose_seed_block (t : Fin 4 → ℝ) : E (transposeSeed t) = (E t).transpose := by
  have h : seedPhases (transposeSeed t) = (seedPhases t).transpose := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [seedPhases,transposeSeed]
  exact congrArg phaseMatrix h

private theorem conjT_transpose (A : M3) : Aᴴ.transpose = (A.transpose)ᴴ :=
  (Matrix.conjTranspose_transpose_eq_transpose_conjTranspose A).symm

/-- The original vertical candidate is the transpose of its own side matrix. -/
theorem vertical_gram {t : Fin 4 → ℝ} {z : Space} (hz : equations (transposeSeed t) z=0) :
    (C z)ᴴ*C z + (E t)ᴴ*E t = (6:ℂ) • (1:M3) := by
  have h := congrArg Matrix.transpose (horizontal_gram hz)
  rw [transpose_seed_block] at h
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_smul,Matrix.transpose_one] at h
  rw [conjT_transpose (B z),conjT_transpose ((E t).transpose),Matrix.transpose_transpose] at h
  exact h

/-- Both physical candidate blocks use unit-modulus entries. -/
theorem side_entries_unit (z : Space) (i j : I3) : Complex.normSq (B z i j)=1 := by
  rw [side_as_phases]
  simp [phaseMatrix,cis,Complex.normSq_eq_norm_sq]

theorem seed_entries_unit (t : Fin 4 → ℝ) (i j : I3) : Complex.normSq (E t i j)=1 := by
  simp [E,phaseMatrix,cis,Complex.normSq_eq_norm_sq]

namespace Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0
open Metric

/-- The two three-by-three Gram conditions of the original horizontal and vertical
candidates hold at the same actual seed for every point of the certified subellipsoid. -/
theorem physical_side_candidates (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2)≤smallRadius) :
    ∃ h v, h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧ (B h).det ≠ 0 ∧ (C v).det ≠ 0 ∧
      B h*(B h)ᴴ = (6:ℂ) • (1:M3) - E (physicalSeed w)*(E (physicalSeed w))ᴴ ∧
      (C v)ᴴ*C v = (6:ℂ) • (1:M3) - (E (physicalSeed w))ᴴ*E (physicalSeed w) ∧
      0 < (signature (B h)).im ∧ (signature (B v)).im < 0 := by
  obtain ⟨⟨h,hh,_⟩,⟨v,hv,_⟩⟩ := ellipsoid_oriented_roots w hw
  exact ⟨h,v,hh.1,hv.1,hh.2.2.1,hv.2.2.1,eq_sub_of_add_eq (horizontal_gram hh.2.1),
    eq_sub_of_add_eq (vertical_gram hv.2.1),hh.2.2.2,hv.2.2.2⟩

end Seed0
end QatlibOpenQuestions.MUB6.SeedAtlas.SideGram
