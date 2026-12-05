module

public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6Model
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MUBNormalization
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiasedGauge

@[expose] public section

open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.MUB

namespace Qatlib.MUB
open scoped Matrix


/-- A gauge, not a restriction on the allowed Hadamard family. -/
def HasStandardGauge (B : Fin 4 → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6)) : Prop :=
  (∀ j, B 0 j = Qatlib.Foundations.PureStateMath.Ket j) ∧
  (∀ r, r ≠ 0 → ∀ j, B r j 0 = (sixthAmplitude : ℂ)) ∧
  ∀ i, B 1 0 i = (sixthAmplitude : ℂ)

/-- Unrestricted four-MUB existence is equivalent to this exact phase gauge. -/
theorem fourBasesExist_iff_phaseGauge :
    FourBasesExist ↔ ∃ B : Fin 4 → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6),
      IsFamily B ∧ HasStandardGauge B := by
  constructor
  · intro h
    obtain ⟨B, hB, hzero⟩ := fourBasesExist_iff_firstKet.mp h
    exact normalize_phase_gauge B hB 0 1 (by decide) 0 hzero
      sixthAmplitude sixthAmplitude_pos sixthAmplitude_sq
  · rintro ⟨B, hB, _⟩
    exact ⟨B, hB⟩

/-- Matrix form of the lossless gauge, retaining all six pair constraints. -/
theorem fourBasesExist_iff_dephasedTriple :
    FourBasesExist ↔ ∃ U V W : Matrix (Fin 6) (Fin 6) ℂ,
      IsUnbiasedTriple U V W ∧
      (∀ j, U 0 j = (sixthAmplitude : ℂ)) ∧
      (∀ j, V 0 j = (sixthAmplitude : ℂ)) ∧
      (∀ j, W 0 j = (sixthAmplitude : ℂ)) ∧
      (∀ i, U i 0 = (sixthAmplitude : ℂ)) := by
  constructor
  · intro h
    obtain ⟨B, hB, hzero, hrow, hcol⟩ := fourBasesExist_iff_phaseGauge.mp h
    refine ⟨columnMatrix (B 1), columnMatrix (B 2), columnMatrix (B 3),
      unbiasedTriple_of_firstKet B hB hzero, ?_, ?_, ?_, ?_⟩
    · exact hrow 1 (by decide)
    · exact hrow 2 (by decide)
    · exact hrow 3 (by decide)
    · exact hcol
  · rintro ⟨U, V, W, h, _⟩
    exact fourBasesExist_iff_unbiasedTriple.mpr ⟨U, V, W, h⟩

end Qatlib.MUB
