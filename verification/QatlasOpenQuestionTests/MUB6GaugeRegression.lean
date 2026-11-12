import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6Gauge
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiasedGauge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.MUB

namespace Tests.MUB6GaugeRegression
open Qatlib.MUB
open scoped Matrix

example : FourBasesExist ↔ ∃ B : Fin 4 → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6),
    IsFamily B ∧ HasStandardGauge B := fourBasesExist_iff_phaseGauge

example (U V W : Matrix (Fin 6) (Fin 6) ℂ)
    (h : IsUnbiasedTriple U V W) :
    ∃ B : Fin 4 → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6), IsFamily B ∧ HasStandardGauge B :=
  fourBasesExist_iff_phaseGauge.mp (fourBasesExist_iff_unbiasedTriple.mpr ⟨U,V,W,h⟩)

-- All 18 first-row entries and five further first-column entries are fixed.
example : (Finset.univ.filter (fun e : Fin 3 × Fin 6 × Fin 6 =>
    e.2.1 = 0 ∨ (e.1 = 0 ∧ e.2.2 = 0))).card = 23 := by decide

-- Remaining phase slots, NOT a claim about the solution manifold's dimension.
example : (Finset.univ.filter (fun e : Fin 3 × Fin 6 × Fin 6 =>
    ¬ (e.2.1 = 0 ∨ (e.1 = 0 ∧ e.2.2 = 0)))).card = 85 := by decide

-- Zero-amplitude inputs do not magically produce a unit phase.
example : Complex.normSq (alignPhase 0 0) = 0 := by norm_num [alignPhase]

example : alignPhase 1 Complex.I * Complex.I = 1 :=
  by simpa using alignPhase_mul (q := 1) (z := Complex.I) (by norm_num) (by norm_num)

-- Generic normalization is not specific to six dimensions or four bases.
example {d k : ℕ} (B : Fin k → Fin d → Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hB : IsFamily B) (r₀ r₁ : Fin k) (hne : r₁ ≠ r₀) (a : Fin d)
    (hzero : ∀ j, B r₀ j = Qatlib.Foundations.PureStateMath.Ket j)
    (q : ℝ) (hq : 0 < q) (hq2 : q ^ 2 = (1 : ℝ) / d) :
    ∃ C : Fin k → Fin d → Qatlib.Foundations.PureStateMath.QState (Fin d), IsFamily C ∧
      (∀ j, C r₀ j = Qatlib.Foundations.PureStateMath.Ket j) ∧
      (∀ r, r ≠ r₀ → ∀ j, C r j a = (q : ℂ)) ∧
      ∀ i, C r₁ a i = (q : ℂ) :=
  normalize_phase_gauge B hB r₀ r₁ hne a hzero q hq hq2

#print axioms QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.isFamily_rephaseColumns
#print axioms QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.isFamily_rephaseCoordinates
#print axioms QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.alignPhase_normSq
#print axioms Qatlib.Concepts.UnbiasedBases.ThreeBasis.MUB.normalize_first_row
#print axioms Qatlib.Concepts.UnbiasedBases.ThreeBasis.MUB.normalize_phase_gauge
#print axioms Qatlib.MUB.fourBasesExist_iff_phaseGauge
#print axioms Qatlib.MUB.fourBasesExist_iff_dephasedTriple

end Tests.MUB6GaugeRegression
