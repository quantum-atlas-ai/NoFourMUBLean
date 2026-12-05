import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualCorrectionData
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.MergedCorrectionDataCandidate
open Polynomial Finset RationalCoefficientDataCandidate ActualCorrectionDataCandidate
open FiniteInverseCorrectionCandidate RationalSqrtTableCandidate
open scoped BigOperators

def transport {d e : ℕ} (h : d=e) (a : Data d) : Data e := h ▸ a

theorem transport_represents {d e : ℕ} (h : d=e) (a : Data d) (p : Polynomial ℚ)
    (ha : Represents d a p) : Represents e (transport h a) p := by cases h; exact ha

noncomputable def positivePoly (p : Polynomial ℚ) (L : ℕ) : Polynomial ℚ :=
  ∑ n ∈ range L,Polynomial.C (coeffQ n)*p^(2*(n+1))

/-- Return the current even power and the accumulated positive correction.
Both are stored vectors. The fixed square is supplied once by the caller. -/
def accumulate (d : ℕ) (square : Data (2*d)) :
    (L : ℕ) → Data (2*L*d) × Data (2*L*d)
  | 0 => (transport (by omega : 0=2*0*d) (constant 1),
      transport (by omega : 0=2*0*d) (constant 0))
  | L+1 =>
      let old := accumulate d square L
      let next := transport (by ring : 2*L*d+2*d=2*(L+1)*d)
        (multiply (2*L*d) (2*d) old.1 square)
      let total := transport (Nat.max_eq_right (Nat.mul_le_mul_right d (by omega : 2*L ≤ 2*(L+1))))
        (add (2*L*d) (2*(L+1)*d) old.2 (scale (2*(L+1)*d) (coeffQ L) next))
      (next,total)

theorem accumulate_represents (d : ℕ) (square : Data (2*d)) (p : Polynomial ℚ)
    (hs : Represents (2*d) square (p^2)) (L : ℕ) :
    Represents (2*L*d) (accumulate d square L).1 (p^(2*L)) ∧
      Represents (2*L*d) (accumulate d square L).2 (positivePoly p L) := by
  induction L with
  | zero =>
    constructor
    · exact transport_represents _ _ _ (by simpa only [pow_zero,Polynomial.C_1] using! constant_represents 1)
    · exact transport_represents _ _ _ (by simpa [positivePoly] using! constant_represents 0)
  | succ L ih =>
    have hp := multiply_represents (2*L*d) (2*d) (accumulate d square L).1 square
      (p^(2*L)) (p^2) ih.1 hs
    have he : p^(2*L)*p^2=p^(2*(L+1)) := by rw [← pow_add]; congr 1
    rw [he] at hp
    have hp' := transport_represents (by ring : 2*L*d+2*d=2*(L+1)*d) _ _ hp
    refine ⟨hp',?_⟩
    have hadd := add_represents _ _ _ _ _ _ ih.2
      (scale_represents _ (coeffQ L) _ _ hp')
    have ht := transport_represents
      (Nat.max_eq_right (Nat.mul_le_mul_right d (by omega : 2*L ≤ 2*(L+1)))) _ _ hadd
    simpa only [positivePoly,sum_range_succ] using! ht

/-- One actual calibration, one materialized correction vector, one square,
then one convolution for each successive even power. -/
def mergedPacket (γ : ℚ) (J L : ℕ) :
    (ℚ × ℚ) × Data (2*J+1) × Data (2*L*(2*J+1)) × ℕ :=
  let packet := correctionPacket γ J
  let f := packet.2.1
  let sq := transport (by omega : (2*J+1)+(2*J+1)=2*(2*J+1))
    (multiply (2*J+1) (2*J+1) f f)
  let total := accumulate (2*J+1) sq L
  (packet.1,f,total.2,packet.2.2)

theorem mergedPacket_represents (γ : ℚ) (J L : ℕ) :
    Represents (2*J+1) (mergedPacket γ J L).2.1 (correctionPolyQ γ J) ∧
      Represents (2*L*(2*J+1)) (mergedPacket γ J L).2.2.1
        (positivePoly (correctionPolyQ γ J) L) ∧
      (mergedPacket γ J L).1=(GainCalibrationCandidate.calibrationData γ).1 ∧
      (mergedPacket γ J L).2.2.2=40 := by
  have hf := correctionPacket_represents γ J
  have hs := multiply_represents _ _ _ _ _ _ hf hf
  have hs' := transport_represents (by omega : (2*J+1)+(2*J+1)=2*(2*J+1)) _ _ hs
  rw [← pow_two] at hs'
  refine ⟨hf,(accumulate_represents _ _ _ hs' L).2,correctionPacket_pair γ J,correctionPacket_count γ J⟩

def accumulatedMultiplications (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => accumulatedMultiplications d L+convolutionMultiplications (2*L*d) (2*d)

theorem accumulatedMultiplications_bound (d L : ℕ) :
    accumulatedMultiplications d L ≤ L*(2*L*d+1)^2 := by
  induction L with
  | zero => simp [accumulatedMultiplications]
  | succ L ih =>
    have hdeg : 2*L*d ≤ 2*(L+1)*d := Nat.mul_le_mul_right d (by omega)
    have hm : (2*L*d+1)^2 ≤ (2*(L+1)*d+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have hi := Nat.mul_le_mul_left L hm
    have hc := convolution_bound (2*L*d) (2*d)
    have he : 2*L*d+2*d+1=2*(L+1)*d+1 := by ring
    rw [accumulatedMultiplications]
    calc
      _ ≤ L*(2*L*d+1)^2+(2*L*d+2*d+1)^2 := Nat.add_le_add ih hc
      _ ≤ L*(2*(L+1)*d+1)^2+(2*(L+1)*d+1)^2 := by rw [he]; exact Nat.add_le_add_right hi _
      _ = (L+1)*(2*(L+1)*d+1)^2 := by ring

#print axioms mergedPacket_represents
#print axioms accumulatedMultiplications_bound
end Qatlib.MergedCorrectionDataCandidate
