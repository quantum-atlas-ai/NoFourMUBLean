import QatlibOpenQuestions.Concepts.ResolventCompiler.DiagonalSimilarity
import QatlibOpenQuestions.Concepts.ResolventCompiler.RootResolventMoments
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. A separated diagonal similarity supplies
the true power inverse, finite moment/node bounds and target projector
error used by the actual source consumer. The similarity condition
number is paid in the norm estimates, not exposed as runtime access. -/
set_option autoImplicit false
namespace Qatlib.SeparatedMatrixCertificateCandidate
open Matrix DiagonalSimilarityCandidate SeparatedScalarCertificateCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def powerInverse (V W : Matrix I I ℂ) (lam : I → ℂ) (n : ℕ) :=
  lift V W (fun i => (1-(lam i)^n)⁻¹)

noncomputable def projector (V W : Matrix I I ℂ) (inside : I → Bool) :=
  lift V W (fun i => if inside i then 1 else 0)

theorem spectral_certificate (M V W : Matrix I I ℂ) (lam : I → ℂ) (inside : I → Bool)
    (hM : M=lift V W lam) (hVW : V*W=1) (hWV : W*V=1) (hκ : ‖V‖*‖W‖ ≤ 6)
    (n : ℕ) (hn : 0 < n) (δ ε : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hε : ε ≤ 1)
    (htail : (1-δ)^n ≤ ε/48) (hsize : 1 ≤ δ*(n : ℝ))
    (hsep : ∀ i, Separated δ (inside i) (lam i)) :
    let B := powerInverse V W lam n
    let P := projector V W inside
    (1-M^n)*B=1 ∧
      (∀ m : Fin n, ‖M^m.val*B‖ ≤ 12) ∧
      (∀ j : Fin n, ‖RootResolventMomentsCandidate.inverseBlock n j M B‖ ≤ 6*(n : ℝ)) ∧
      ‖B-P‖ ≤ ε/4 ∧ P*P=P ∧ M*P=P*M := by
  try dsimp only
  let q := (1-δ)^n
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) _
  have hc := coarse_constants q ε hq0 hε htail
  have hq1 : q < 1 := hc.1
  have hdenpos : 0 < 1-q := by linarith
  have hs (i : I) := scalar_certificate (lam i) (inside i) δ q n hδ hc.1 le_rfl (hsep i)
  have hpow (m : ℕ) : M^m=lift V W (fun i => (lam i)^m) := by
    rw [hM,lift_pow V W hVW hWV]
  have hden : 1-M^n=lift V W (fun i => 1-(lam i)^n) := by
    rw [hpow n,← lift_one V W hVW,lift_sub]
  have hb : (1-M^n)*powerInverse V W lam n=1 := by
    rw [hden,powerInverse]
    exact (lift_inverse_pair V W hVW hWV _ (fun i => (hs i).1)).1
  have hm (m : Fin n) : ‖M^m.val*powerInverse V W lam n‖ ≤ 12 := by
    rw [hpow m.val,powerInverse,lift_mul V W hWV]
    exact (lift_norm V W hκ _ ((1-q)⁻¹) (by positivity)
      (fun i => (hs i).2.1 m.val (by omega))).trans hc.2.1
  have herr : ‖powerInverse V W lam n-projector V W inside‖ ≤ ε/4 := by
    rw [powerInverse,projector,lift_sub]
    exact (lift_norm V W hκ _ (q/(1-q)) (by positivity)
      (fun i => (hs i).2.2.1)).trans hc.2.2
  have hnode (j : Fin n) : ‖RootResolventMomentsCandidate.inverseBlock n j M (powerInverse V W lam n)‖ ≤ 6*(n : ℝ) := by
    let z := FiniteRootPolynomialCandidate.rootPhase n j
    have hz : ‖z‖=1 := by simp [z,FiniteRootPolynomialCandidate.rootPhase,norm_primRoot]
    let D : I → ℂ := fun i => 1-z*lam i
    let R := lift V W (fun i => (D i)⁻¹)
    have hd : 1-z • M=lift V W D := by
      rw [hM,lift_smul,← lift_one V W hVW,lift_sub]
    have hR : (1-z • M)*R=1 := by
      rw [hd]
      exact (lift_inverse_pair V W hVW hWV D (fun i => ((hs i).2.2.2 z hz).1)).1
    have hi := RootResolventMomentsCandidate.inverse_pair n hn j M (powerInverse V W lam n) hb
    have heq : RootResolventMomentsCandidate.inverseBlock n j M (powerInverse V W lam n)=R := by
      calc
        _ = RootResolventMomentsCandidate.inverseBlock n j M (powerInverse V W lam n)*((1-z • M)*R) := by
          rw [hR,Matrix.mul_one]
        _ = (RootResolventMomentsCandidate.inverseBlock n j M (powerInverse V W lam n)*(1-z • M))*R :=
          (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [hi.2,Matrix.one_mul]
    rw [heq]
    have hnorm : ‖R‖ ≤ 6*δ⁻¹ := lift_norm V W hκ _ _ (by positivity) (fun i => ((hs i).2.2.2 z hz).2)
    have hg : δ⁻¹ ≤ (n : ℝ) := (inv_le_iff_one_le_mul₀ hδ).2 (by nlinarith)
    exact hnorm.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  have hP : projector V W inside*projector V W inside=projector V W inside := by
    rw [projector,lift_mul V W hWV]
    apply congrArg (lift V W)
    funext i
    cases inside i <;> norm_num
  have hcomm : M*projector V W inside=projector V W inside*M := by
    rw [hM,projector,lift_mul V W hWV,lift_mul V W hWV]
    apply congrArg (lift V W)
    funext i
    exact mul_comm _ _
  exact ⟨hb,hm,hnode,herr,hP,hcomm⟩

#print axioms spectral_certificate
end Qatlib.SeparatedMatrixCertificateCandidate
