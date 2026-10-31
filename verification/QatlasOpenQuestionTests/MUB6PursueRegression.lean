import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6Model
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6BoxExclusion
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge

open QuantumAlgorithm QuantumAlgorithm.MUB QuantumAlgorithm.ComplexBox
open scoped Matrix

example : rejectsUnbiased6 (1 / 4) (1 / 4) = true := by norm_num [rejectsUnbiased6]
example : rejectsUnbiased6 (1 / 3) (1 / 3) = false := by norm_num [rejectsUnbiased6]
example : rejectsUnbiased6 1 0 = false := by norm_num [rejectsUnbiased6]
example : rejectsUnbiased6 0 0 = true := by norm_num [rejectsUnbiased6]

example (z : ℂ) (hre : |z.re| ≤ (1 : ℝ) / 4) (him : |z.im| ≤ (1 : ℝ) / 4) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  apply rejectsUnbiased6_sound (a := 1 / 4) (b := 1 / 4) (by norm_num [rejectsUnbiased6]) z
  · simpa using hre
  · simpa using him

example {U : Matrix (Fin 6) (Fin 6) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) :
    IsFamily (applyCommonUnitary U B) ↔ IsFamily B :=
  isFamily_applyCommonUnitary_iff hU B

example (i : Fin 6) : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Normalized (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) := normalized_column orthonormalColumns_ket i

example (B : Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : OrthonormalColumns B) :
    columnMatrix B ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  columnMatrix_mem_unitary B hB

example (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : IsFamily B) :
    ∃ U : Matrix (Fin 6) (Fin 6) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsFamily (applyCommonUnitary U B) ∧
      ∀ i, applyCommonUnitary U B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i :=
  normalize_selected_basis B hB 0

example : FourBasesExist ↔
    ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
      IsFamily B ∧ ∀ i, B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i :=
  fourBasesExist_iff_firstKet

-- The unrestricted MUB predicate plus a Ket basis forces all other coordinates.
example (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : IsFamily B)
    (hzero : ∀ i, B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) (s : Fin 4)
    (hs : (0 : Fin 4) ≠ s) (i j : Fin 6) :
    Complex.normSq (B s j i) = (1 : ℝ) / 6 :=
  coordinate_normSq_of_ket_basis B hB 0 s hzero hs i j

-- Translated closed-box checks: valid shifted box, rejected outer box, invalid radii.
example : rejectsUnbiased6Translated (1 / 8) (-1 / 8) (1 / 8) (1 / 8) = true := by
  norm_num [rejectsUnbiased6Translated]
example : rejectsUnbiased6Translated (1 / 2) 0 0 0 = false := by
  norm_num [rejectsUnbiased6Translated]
example : rejectsUnbiased6Translated 1 0 (-1) 0 = false := by
  norm_num [rejectsUnbiased6Translated]
example : rejectsUnbiased6Translated 0 0 (1 / 4) (1 / 4) = true := by
  norm_num [rejectsUnbiased6Translated]

example (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rejectsUnbiased6Translated 0 0 a b = rejectsUnbiased6 a b :=
  rejectsUnbiased6Translated_zero a b ha hb

-- The two weak inequalities deliberately include edges and corners.
example (z : ℂ)
    (hre : |z.re - ((1 / 8 : ℚ) : ℝ)| ≤ ((1 / 8 : ℚ) : ℝ))
    (him : |z.im - ((-1 / 8 : ℚ) : ℝ)| ≤ ((1 / 8 : ℚ) : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  exact rejectsUnbiased6Translated_sound
    (cx := 1 / 8) (cy := -1 / 8) (a := 1 / 8) (b := 1 / 8)
    (by norm_num [rejectsUnbiased6Translated]) z hre him

-- Exact lower-envelope checks: outside, near-circle, invalid radius, and center.
example : rejectsUnbiased6TranslatedOutside 1 (-1) (1 / 4) (1 / 4) = true := by
  norm_num [rejectsUnbiased6TranslatedOutside]
example : rejectsUnbiased6TranslatedOutside (1 / 2) 0 (1 / 4) 0 = false := by
  norm_num [rejectsUnbiased6TranslatedOutside]
example : rejectsUnbiased6TranslatedOutside 0 0 0 0 = false := by
  norm_num [rejectsUnbiased6TranslatedOutside]
example : rejectsUnbiased6TranslatedOutside 1 0 (-1) 0 = false := by
  norm_num [rejectsUnbiased6TranslatedOutside]

-- The combined check proves both 0-near and far-from-0 boxes sound.
example : rejectsUnbiased6TranslatedEither 0 0 (1 / 4) (1 / 4) = true := by
  norm_num [rejectsUnbiased6TranslatedEither, rejectsUnbiased6Translated,
    rejectsUnbiased6TranslatedOutside]
example : rejectsUnbiased6TranslatedEither 1 0 (1 / 4) (1 / 4) = true := by
  norm_num [rejectsUnbiased6TranslatedEither, rejectsUnbiased6Translated,
    rejectsUnbiased6TranslatedOutside]
example : rejectsUnbiased6TranslatedEither (1 / 2) 0 (1 / 4) 0 = false := by
  norm_num [rejectsUnbiased6TranslatedEither, rejectsUnbiased6Translated,
    rejectsUnbiased6TranslatedOutside]

-- Soundness is quantified over every point, including an outer box's closed edges.
example (z : ℂ)
    (hre : |z.re - ((1 : ℚ) : ℝ)| ≤ ((1 / 4 : ℚ) : ℝ))
    (him : |z.im - ((0 : ℚ) : ℝ)| ≤ ((1 / 4 : ℚ) : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  exact rejectsUnbiased6TranslatedOutside_sound
    (cx := 1) (cy := 0) (a := 1 / 4) (b := 1 / 4)
    (by norm_num [rejectsUnbiased6TranslatedOutside]) z hre him

example (z : ℂ)
    (hre : |z.re - ((1 : ℚ) : ℝ)| ≤ ((1 / 4 : ℚ) : ℝ))
    (him : |z.im - ((0 : ℚ) : ℝ)| ≤ ((1 / 4 : ℚ) : ℝ)) :
    Complex.normSq z ≠ (1 : ℝ) / 6 := by
  exact rejectsUnbiased6TranslatedEither_sound
    (cx := 1) (cy := 0) (a := 1 / 4) (b := 1 / 4)
    (by norm_num [rejectsUnbiased6TranslatedEither,
      rejectsUnbiased6Translated, rejectsUnbiased6TranslatedOutside]) z hre him

-- Binding: a certified box cannot contain any coordinate of a nonfirst MUB base.
example (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : IsFamily B)
    (hzero : ∀ i, B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) (s : Fin 4)
    (hs : (0 : Fin 4) ≠ s) (i j : Fin 6)
    (cx cy a b : ℚ)
    (hcheck : rejectsUnbiased6TranslatedEither cx cy a b = true)
    (hre : |(B s j i).re - (cx : ℝ)| ≤ (a : ℝ))
    (him : |(B s j i).im - (cy : ℝ)| ≤ (b : ℝ)) : False := by
  have hnorm := coordinate_normSq_of_ket_basis B hB 0 s hzero hs i j
  exact (rejectsUnbiased6TranslatedEither_sound hcheck (B s j i) hre him) hnorm

-- The matrix translation preserves all six unordered pairs of MUB constraints.
example (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : IsFamily B)
    (hzero : ∀ i, B 0 i = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket i) :
    IsUnbiasedTriple (columnMatrix (B 1)) (columnMatrix (B 2))
      (columnMatrix (B 3)) :=
  unbiasedTriple_of_firstKet B hB hzero

example : FourBasesExist →
    ∃ U V W : Matrix (Fin 6) (Fin 6) ℂ, IsUnbiasedTriple U V W :=
  fourBasesExist_imp_unbiasedTriple

example (U V W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : IsUnbiasedTriple U V W) (i j : Fin 6) :
    Complex.normSq (((U)ᴴ * V) i j) = (1 : ℝ) / 6 := by
  rcases h with ⟨_, _, _, _, _, _, hUV, _, _⟩
  exact hUV i j

-- Converse: a full unrestricted triple reconstructs all four orthonormal MUB bases.
example (U V W : Matrix (Fin 6) (Fin 6) ℂ) (h : IsUnbiasedTriple U V W) :
    IsFamily (familyOfUnbiasedTriple U V W) :=
  isFamily_of_unbiasedTriple U V W h

example : FourBasesExist ↔
    ∃ U V W : Matrix (Fin 6) (Fin 6) ℂ, IsUnbiasedTriple U V W :=
  fourBasesExist_iff_unbiasedTriple

-- Reverse pairs, omitted by an ordered-only check, are really covered.
example (U V W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : IsUnbiasedTriple U V W) (i j : Fin 6) :
    Complex.normSq
      (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (familyOfUnbiasedTriple U V W 3 i)
        (familyOfUnbiasedTriple U V W 1 j)) = (1 : ℝ) / 6 :=
  (isFamily_of_unbiasedTriple U V W h).2 3 1 (by decide) i j

#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.orthonormalColumns_of_unitary
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normSq_inner_comm
#print axioms QuantumAlgorithm.MUB.isFamily_of_unbiasedTriple
#print axioms QuantumAlgorithm.MUB.fourBasesExist_iff_unbiasedTriple
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.columnMatrix_conjTranspose_mul_apply
#print axioms QuantumAlgorithm.MUB.unbiasedTriple_of_firstKet
#print axioms QuantumAlgorithm.MUB.fourBasesExist_imp_unbiasedTriple
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.inner_ket_eq_coordinate
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.coordinate_normSq_of_ket_basis
#print axioms QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_ge_of_translated_abs_le
#print axioms QuantumAlgorithm.ComplexBox.rejectsUnbiased6TranslatedOutside_sound
#print axioms QuantumAlgorithm.ComplexBox.rejectsUnbiased6TranslatedEither_sound
#print axioms QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_le_of_translated_abs_le
#print axioms QuantumAlgorithm.ComplexBox.rejectsUnbiased6Translated_sound
#print axioms QuantumAlgorithm.MUB.fourBasesExist_iff_firstKet
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.columnMatrix_mem_unitary
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalize_selected_basis
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.isFamily_applyCommonUnitary_iff
#print axioms QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.normSq_le_of_abs_le
#print axioms QuantumAlgorithm.ComplexBox.rejectsUnbiased6_sound
