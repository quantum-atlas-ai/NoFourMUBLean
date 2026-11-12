import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhasePointBounds
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RationalPhase
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhaseCoverConsumer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis
open QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge

namespace Qatlib.MUB6Root
open MUB MUB6Phase.Exact
open scoped BigOperators
abbrev QSource := Matrix (Fin 6) (Fin 6) QComplex
noncomputable def sourceCast (A : QSource) : MatrixSix := fun i j => cast (A i j)
def qconj (z : QComplex) : QComplex := (z.1,-z.2)
theorem cast_conj (z : QComplex) : cast (qconj z)=(starRingEnd ℂ) (cast z) := by
  apply Complex.ext <;> simp [qconj,MUB6Phase.Exact.cast]
theorem cast_sum (f : Fin 5 → QComplex) : cast (∑ i, f i)=∑ i, cast (f i) := by
  apply Complex.ext <;> simp [Fin.sum_univ_succ,MUB6Phase.Exact.cast]

def waveQ (A : QSource) (m : QVec 5) (j : Fin 6) : QComplex :=
  qadd (qconj (A 0 j)) (∑ k : Fin 5, qmul (qconj (A k.succ j)) (qPolynomial (m k)))
def columnQ (A : QSource) (m : QVec 5) (j : Fin 6) (k : Fin 5) : QComplex :=
  qmul (qmul (qconj (A k.succ j)) (0,1)) (qPolynomial (m k))

theorem waveQ_cast (A : QSource) (m : QVec 5) (j : Fin 6) :
    cast (waveQ A m j)=polynomialWave (sourceCast A) (fun k => (m k : ℝ)) j := by
  simp only [waveQ,cast_add,cast_sum,cast_mul,cast_conj,cast_polynomial,polynomialWave,sourceCast]
theorem columnQ_cast (A : QSource) (m : QVec 5) (j : Fin 6) (k : Fin 5) :
    cast (columnQ A m j k)=polynomialColumn (sourceCast A) (fun k => (m k : ℝ)) j k := by
  have hi : cast (0,1)=Complex.I := by apply Complex.ext <;> simp [MUB6Phase.Exact.cast]
  simp only [columnQ,cast_mul,cast_conj,cast_polynomial,hi,polynomialColumn,sourceCast]

def residualQ (A : QSource) (m : QVec 5) : QVec 5 := fun j =>
  (waveQ A m j.castSucc).1^2+(waveQ A m j.castSucc).2^2-6
def jacobianQ (A : QSource) (m : QVec 5) : QMat 5 := fun j k =>
  2*((waveQ A m j.castSucc).1*(columnQ A m j.castSucc k).1+
     (waveQ A m j.castSucc).2*(columnQ A m j.castSucc k).2)

theorem residualQ_cast (A : QSource) (m : QVec 5) (j : Fin 5) :
    (residualQ A m j : ℝ)=polynomialResidual (sourceCast A) (fun k => (m k : ℝ)) j := by
  rw [polynomialResidual,← waveQ_cast]
  simp [residualQ,MUB6Phase.Exact.cast,Complex.normSq_apply,pow_two]
theorem jacobianQ_cast (A : QSource) (m : QVec 5) (j k : Fin 5) :
    (jacobianQ A m j k : ℝ)=polynomialJacobian (sourceCast A) (fun k => (m k : ℝ)) j k := by
  rw [polynomialJacobian,← waveQ_cast,← columnQ_cast]
  simp [jacobianQ,MUB6Phase.Exact.cast,Complex.mul_re]

def waveErrorQ (eta : ℚ) : ℚ := 6*eta+5*(1+eta)/100000000
def phaseErrorQ (eta : ℚ) : ℚ := eta+(1+eta)/100000000
def residualErrorQ (eta : ℚ) : ℚ := waveErrorQ eta*(12+waveErrorQ eta)
def jacobianErrorQ (eta : ℚ) : ℚ := 2*(waveErrorQ eta+(6+waveErrorQ eta)*phaseErrorQ eta)

def polynomialWitness (A : QSource) (eta : ℚ) (M : QMat 5) (b : QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge.Box (Fin 5)) : Witness 5 where
  M := M
  f := residualQ A (midpoint b)
  fr := fun _ => residualErrorQ eta
  C := jacobianQ A (midpoint b)
  D := fun _ j => jacobianErrorQ eta+2*(∑ k, radius b k)+12*radius b j

theorem polynomialWitness_bounds (H : MatrixSix) (A : QSource) (eta : ℚ)
    (he : 0 ≤ eta) (hH : ∀ i j, ‖H i j‖ ≤ 1)
    (hA : ∀ i j, ‖H i j-sourceCast A i j‖ ≤ (eta : ℝ))
    (b : QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge.Box (Fin 5)) (hm : ∀ k, |midpoint b k| ≤ 7) (M : QMat 5) :
    Bounds (residual H) (jacobian H) b (polynomialWitness A eta M b) := by
  have her : (residualErrorQ eta : ℝ)=residualError (eta : ℝ) := by
    simp [residualErrorQ,waveErrorQ,residualError,scalarWaveError]
  have hej : (jacobianErrorQ eta : ℝ)=jacobianPointError (eta : ℝ) := by
    simp [jacobianErrorQ,waveErrorQ,phaseErrorQ,jacobianPointError,scalarWaveError,scalarPhaseError]
  have he' : (0 : ℝ) ≤ (eta : ℝ) := by exact_mod_cast he
  have hm' (k : Fin 5) : |(midpoint b k : ℝ)| ≤ 7 := by
    simpa using (Rat.cast_mono (K := ℝ) (hm k))
  apply bounds_of_center H hH b (polynomialWitness A eta M b) (fun _ _ => jacobianErrorQ eta)
  · intro j
    change |residual H (fun k => (midpoint b k : ℝ)) j-(residualQ A (midpoint b) j : ℝ)| ≤ (residualErrorQ eta : ℝ)
    rw [residualQ_cast,her]
    exact residual_point_error H (sourceCast A) (eta : ℝ) he' hH hA _ hm' j
  · intro j k
    change |jacobian H (fun k => (midpoint b k : ℝ)) j k-(jacobianQ A (midpoint b) j k : ℝ)| ≤ (jacobianErrorQ eta : ℝ)
    rw [jacobianQ_cast,hej]
    exact jacobian_point_error H (sourceCast A) (eta : ℝ) he' hH hA _ hm' j k
  · intro i j
    exact le_rfl

def polynomialBoundsCheck (A : QSource) (eta : ℚ) (b : QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge.Box (Fin 5)) (w : Witness 5) : Bool :=
  decide (0 ≤ eta ∧ (∀ k, |midpoint b k| ≤ 7) ∧
    w.f=(polynomialWitness A eta w.M b).f ∧ w.fr=(polynomialWitness A eta w.M b).fr ∧
    w.C=(polynomialWitness A eta w.M b).C ∧ w.D=(polynomialWitness A eta w.M b).D)

theorem polynomialBoundsCheck_sound (H : MatrixSix) (A : QSource) (eta : ℚ)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-sourceCast A i j‖ ≤ (eta : ℝ))
    (b : QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge.Box (Fin 5)) (w : Witness 5) (hc : polynomialBoundsCheck A eta b w=true) :
    Bounds (residual H) (jacobian H) b w := by
  obtain ⟨he,hm,hf,hfr,hC,hD⟩ := of_decide_eq_true hc
  have hw : w=polynomialWitness A eta w.M b := by
    cases w
    simp_all [polynomialWitness]
  rw [hw]
  exact polynomialWitness_bounds H A eta he hH hA b hm w.M

/-- Only the actual source enclosure and finite whole-root acceptance remain as inputs. -/
theorem no_four_of_polynomial_cover (H : MatrixSix) (A : QSource) (eta : ℚ)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-sourceCast A i j‖ ≤ (eta : ℝ))
    (c : CoverTree 5 48) (hc : coverCheck phaseTarget (polynomialBoundsCheck A eta) phaseRoot c=true)
    (B : Fin 4 → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6)) (h0 : ∀ j, B 0 j=Qatlib.Foundations.PureStateMath.Ket j)
    (h1 : ∀ j, B 1 j=fun i => normalizeHadamard H i j) : ¬ IsFamily B :=
  no_four_of_checked_phase_cover H (polynomialBoundsCheck A eta)
    (polynomialBoundsCheck_sound H A eta hH hA) c hc B h0 h1
end Qatlib.MUB6Root
