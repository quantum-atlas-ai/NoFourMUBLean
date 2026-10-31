import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6Gauge
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

/-!
# Exact unnormalized Hadamard triples for four six-dimensional MUBs

The final predicates use only integer constants. Square roots occur solely
in the proved normalization equivalence, not in the polynomial constraints.
-/
namespace QuantumAlgorithm.MUB
open scoped Matrix

/-- All three Gram equations and all six families of squared-modulus equations. -/
def IsHadamardTriple (H K L : MatrixSix) : Prop :=
  Hᴴ * H = (6 : ℂ) • (1 : MatrixSix) ∧
  Kᴴ * K = (6 : ℂ) • (1 : MatrixSix) ∧
  Lᴴ * L = (6 : ℂ) • (1 : MatrixSix) ∧
  (∀ i j, Complex.normSq (H i j) = 1) ∧
  (∀ i j, Complex.normSq (K i j) = 1) ∧
  (∀ i j, Complex.normSq (L i j) = 1) ∧
  (∀ i j, Complex.normSq ((Hᴴ * K) i j) = 6) ∧
  (∀ i j, Complex.normSq ((Hᴴ * L) i j) = 6) ∧
  (∀ i j, Complex.normSq ((Kᴴ * L) i j) = 6)

/-- Complete normalized and unnormalized triple constraints are equivalent. -/
theorem isUnbiasedTriple_normalizeHadamard_iff (H K L : MatrixSix) :
    IsUnbiasedTriple (normalizeHadamard H) (normalizeHadamard K)
      (normalizeHadamard L) ↔ IsHadamardTriple H K L := by
  have he (x : ℝ) : (1 / 6 : ℝ) * x = 1 / 6 ↔ x = 1 := by constructor <;> intro h <;> linarith
  have hr (x : ℝ) : (1 / 36 : ℝ) * x = 1 / 6 ↔ x = 6 := by constructor <;> intro h <;> linarith
  unfold IsUnbiasedTriple IsHadamardTriple
  simp_rw [normalizeHadamard_unitary_iff, normSq_normalizeHadamard_entry,
    normSq_normalizeHadamard_relative, he, hr]

/-- Normalization has an exact inverse, since the chosen modulus is positive. -/
theorem exists_normalizeHadamard (U : MatrixSix) :
    ∃ H : MatrixSix, normalizeHadamard H = U := by
  have hq : (sixthAmplitude : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt sixthAmplitude_pos)
  refine ⟨(sixthAmplitude : ℂ)⁻¹ • U, ?_⟩
  simp [normalizeHadamard, smul_smul, hq]

/-- Normalized positive gauge entries correspond exactly to unnormalized ones. -/
theorem normalizeHadamard_entry_eq_iff (A : MatrixSix) (i j : Fin 6) :
    normalizeHadamard A i j = (sixthAmplitude : ℂ) ↔ A i j = 1 := by
  have hq : (sixthAmplitude : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt sixthAmplitude_pos)
  change (sixthAmplitude : ℂ) * A i j = (sixthAmplitude : ℂ) ↔ _
  constructor
  · intro h
    exact (mul_left_cancel₀ hq) (by simpa using h)
  · intro h
    simp [h]

end QuantumAlgorithm.MUB

namespace QuantumAlgorithm.MUB
open scoped Matrix

/-- Integer-coefficient constraints with fixed first rows and one first column. -/
def IsDephasedHadamardTriple (H K L : MatrixSix) : Prop :=
  IsHadamardTriple H K L ∧
  (∀ j, H 0 j = 1) ∧ (∀ j, K 0 j = 1) ∧
  (∀ j, L 0 j = 1) ∧ (∀ i, H i 0 = 1)

/-- Exact radical-free existence formulation of the original four-basis question. -/
theorem fourBasesExist_iff_dephasedHadamardTriple :
    FourBasesExist ↔ ∃ H K L : MatrixSix, IsDephasedHadamardTriple H K L := by
  constructor
  · intro h
    obtain ⟨U,V,W,ht,hu,hv,hw,hcol⟩ := fourBasesExist_iff_dephasedTriple.mp h
    obtain ⟨H,hH⟩ := exists_normalizeHadamard U
    obtain ⟨K,hK⟩ := exists_normalizeHadamard V
    obtain ⟨L,hL⟩ := exists_normalizeHadamard W
    refine ⟨H,K,L,?_,?_,?_,?_,?_⟩
    · apply (isUnbiasedTriple_normalizeHadamard_iff H K L).mp
      rw [hH,hK,hL]
      exact ht
    · intro j
      apply (normalizeHadamard_entry_eq_iff H 0 j).mp
      rw [hH]
      exact hu j
    · intro j
      apply (normalizeHadamard_entry_eq_iff K 0 j).mp
      rw [hK]
      exact hv j
    · intro j
      apply (normalizeHadamard_entry_eq_iff L 0 j).mp
      rw [hL]
      exact hw j
    · intro i
      apply (normalizeHadamard_entry_eq_iff H i 0).mp
      rw [hH]
      exact hcol i
  · rintro ⟨H,K,L,ht,_⟩
    exact fourBasesExist_iff_unbiasedTriple.mpr
      ⟨normalizeHadamard H, normalizeHadamard K, normalizeHadamard L,
        (isUnbiasedTriple_normalizeHadamard_iff H K L).mpr ht⟩

/-- Fill the first row and first column with ones; 25 complex entries remain. -/
def extendDephasedFirst (X : Matrix (Fin 5) (Fin 5) ℂ) : MatrixSix :=
  fun i j => Fin.cases 1 (fun a => Fin.cases 1 (X a) j) i

/-- Fill the first row with ones; 30 complex entries remain. -/
def extendDephasedOther (Y : Matrix (Fin 5) (Fin 6) ℂ) : MatrixSix :=
  fun i j => Fin.cases 1 (fun a => Y a j) i

end QuantumAlgorithm.MUB

namespace QuantumAlgorithm.MUB
open scoped Matrix

/-- Exact extraction/reconstruction; no choices of sample points are involved. -/
theorem extendDephasedFirst_restrict (H : MatrixSix)
    (hr : ∀ j, H 0 j = 1) (hc : ∀ i, H i 0 = 1) :
    extendDephasedFirst (fun i j => H i.succ j.succ) = H := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · exact (hr j).symm
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact (hc a.succ).symm
    · rfl

theorem extendDephasedOther_restrict (K : MatrixSix)
    (hr : ∀ j, K 0 j = 1) :
    extendDephasedOther (fun i j => K i.succ j) = K := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · exact (hr j).symm
  · rfl

/-- Only 25+30+30 complex unknowns remain. Every original equation is retained. -/
def ReducedHadamardSystem (X : Matrix (Fin 5) (Fin 5) ℂ)
    (Y Z : Matrix (Fin 5) (Fin 6) ℂ) : Prop :=
  IsHadamardTriple (extendDephasedFirst X) (extendDephasedOther Y)
    (extendDephasedOther Z)

/-- The arbitrary-four-MUB proposition is exactly a finite polynomial system
    with 85 complex unknowns, or 170 real coordinates. -/
theorem fourBasesExist_iff_reducedHadamardSystem :
    FourBasesExist ↔
      ∃ X : Matrix (Fin 5) (Fin 5) ℂ,
      ∃ Y Z : Matrix (Fin 5) (Fin 6) ℂ, ReducedHadamardSystem X Y Z := by
  constructor
  · intro h
    obtain ⟨H,K,L,ht,hrH,hrK,hrL,hcH⟩ :=
      fourBasesExist_iff_dephasedHadamardTriple.mp h
    refine ⟨(fun i j => H i.succ j.succ), (fun i j => K i.succ j),
      (fun i j => L i.succ j), ?_⟩
    unfold ReducedHadamardSystem
    rw [extendDephasedFirst_restrict H hrH hcH,
      extendDephasedOther_restrict K hrK, extendDephasedOther_restrict L hrL]
    exact ht
  · rintro ⟨X,Y,Z,h⟩
    exact fourBasesExist_iff_unbiasedTriple.mpr
      ⟨normalizeHadamard (extendDephasedFirst X),
        normalizeHadamard (extendDephasedOther Y),
        normalizeHadamard (extendDephasedOther Z),
        (isUnbiasedTriple_normalizeHadamard_iff _ _ _).mpr h⟩

end QuantumAlgorithm.MUB

namespace QuantumAlgorithm.MUB

/-- All retained unknowns still lie on the unit circle, not in a relaxed disk. -/
theorem reducedHadamardSystem_normSq
    {X : Matrix (Fin 5) (Fin 5) ℂ} {Y Z : Matrix (Fin 5) (Fin 6) ℂ}
    (h : ReducedHadamardSystem X Y Z) :
    (∀ i j, Complex.normSq (X i j) = 1) ∧
    (∀ i j, Complex.normSq (Y i j) = 1) ∧
    (∀ i j, Complex.normSq (Z i j) = 1) := by
  rcases h with ⟨_,_,_,hH,hK,hL,_,_,_⟩
  exact ⟨(fun i j => hH i.succ j.succ),
    (fun i j => hK i.succ j), (fun i j => hL i.succ j)⟩

/-- The exact unit-circle equations imply a compact rational bounding box. -/
theorem component_bounds_of_normSq_one (z : ℂ) (h : Complex.normSq z = 1) :
    |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  rw [Complex.normSq_apply] at h
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

end QuantumAlgorithm.MUB
