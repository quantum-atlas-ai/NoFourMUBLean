import QatlibOpenQuestions.Concepts.ResolventCompiler.FourierMomentBlocks
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridBalanceNorm
import Qatlib.Concepts.CoherentSim.FactorialTaylor.FactorialTaylorConsumers
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.TaylorBounds
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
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
/-! OQ source-PR candidate. Finite moment and node bounds control the
actual ideal grid inverse without a data-dimension factor. The node and
power bounds are explicit spectral inputs, not consequences of notation. -/
set_option autoImplicit false
namespace Qatlib.FourierMomentBoundsCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FourierResolventCertificateCandidate FourierMomentBlocksCandidate
open RootResolventMomentsCandidate GridBalanceNormCandidate
open scoped Matrix.Norms.L2Operator

theorem rect_mul_bound {K L J : Type} [Fintype K] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J] (A : Matrix K L ℂ) (B : Matrix L J ℂ) (a b : ℝ)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A*B‖ ≤ a*b :=
  (Matrix.l2_opNorm_mul A B).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

variable {I : Type} [Fintype I] [DecidableEq I]

theorem zero_column (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) :
    inverseUnbalanced n M B*encodingFiber (⟨0,hn⟩ : Fin n)=
      GridBlockNormCandidate.column (fun x : Fin n => IntegerResolventMomentsCandidate.moment n (x : ℤ) M B) := by
  ext ⟨x,i⟩ j
  change (∑ z : Fin n × I, inverseUnbalanced n M B (x,i) z*encodingFiber (⟨0,hn⟩ : Fin n) z j)=_
  simp [Fintype.sum_prod_type,encodingFiber,GridBlockNormCandidate.column,inverse_entry n hn,ite_and]

theorem zero_row (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) :
    (encodingFiber (I := I) (⟨0,hn⟩ : Fin n))ᴴ*inverseUnbalanced n M B=
      GridBlockNormCandidate.row (fun y : Fin n => IntegerResolventMomentsCandidate.moment n (-(y : ℤ)) M B) := by
  ext i ⟨y,j⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,encodingFiber,Matrix.conjTranspose_apply,
    GridBlockNormCandidate.row,inverse_entry n hn,ite_and,apply_ite]

theorem zeroProjector_frame (n : ℕ) (hn : 0 < n) :
    zeroProjector (I := I) n=encodingFiber (⟨0,hn⟩ : Fin n)*(encodingFiber (I := I) (⟨0,hn⟩ : Fin n))ᴴ := by
  ext ⟨x,i⟩ ⟨y,j⟩
  change (if (x,i)=(y,j) then (if x.val=0 then (1 : ℂ) else 0) else 0)=
    ∑ k : I, encodingFiber (⟨0,hn⟩ : Fin n) (x,i) k*
      (starRingEnd ℂ) (encodingFiber (⟨0,hn⟩ : Fin n) (y,j) k)
  by_cases hx : x.val=0
  · have hxx : x=(⟨0,hn⟩ : Fin n) := Fin.ext hx
    subst x
    by_cases hy : y.val=0
    · have hyy : y=(⟨0,hn⟩ : Fin n) := Fin.ext hy
      subst y
      simp [encodingFiber]
    · have hyy : y≠(⟨0,hn⟩ : Fin n) := fun h => hy (congrArg Fin.val h)
      simp [encodingFiber,hyy,Ne.symm hyy]
  · have hxx : x≠(⟨0,hn⟩ : Fin n) := fun h => hx (congrArg Fin.val h)
    simp [encodingFiber,hx,hxx]

theorem zero_bounds (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ)
    (hm : ∀ m : Fin n, ‖M^m.val*B‖ ≤ 12) :
    ‖zeroProjector n*inverseUnbalanced n M B‖ ≤ 12*Real.sqrt (n : ℝ) ∧
      ‖inverseUnbalanced n M B*zeroProjector n‖ ≤ 12*Real.sqrt (n : ℝ) ∧
      ‖zeroProjector n*inverseUnbalanced n M B*zeroProjector n‖ ≤ 12 := by
  let F : Matrix (Fin n × I) I ℂ := encodingFiber (⟨0,hn⟩ : Fin n)
  have hF : IsIsometry F := encodingFiber_isIsometry _
  have hFn : ‖F‖ ≤ 1 := isometry_norm_le hF
  have hFh : ‖Fᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hFn
  have hc : ‖inverseUnbalanced n M B*F‖ ≤ 12*Real.sqrt (n : ℝ) := by
    dsimp only [F]
    erw [zero_column n hn]
    simpa only [Fintype.card_fin] using GridBlockNormCandidate.column_bound
      (fun x : Fin n => IntegerResolventMomentsCandidate.moment n (x : ℤ) M B) 12 (by norm_num)
      (fun x => IntegerResolventMomentsCandidate.moment_bound n hn (x : ℤ) M B 12 hm)
  have hr : ‖Fᴴ*inverseUnbalanced n M B‖ ≤ 12*Real.sqrt (n : ℝ) := by
    dsimp only [F]
    erw [zero_row n hn]
    simpa only [Fintype.card_fin] using GridBlockNormCandidate.row_bound
      (fun x : Fin n => IntegerResolventMomentsCandidate.moment n (-(x : ℤ)) M B) 12 (by norm_num)
      (fun x => IntegerResolventMomentsCandidate.moment_bound n hn (-(x : ℤ)) M B 12 hm)
  have hp : zeroProjector (I := I) n=F*Fᴴ := zeroProjector_frame n hn
  have hb : ‖B‖ ≤ 12 := by simpa using hm ⟨0,hn⟩
  have he : Fᴴ*inverseUnbalanced n M B*F=B := inverse_zero_corner n hn M B
  refine ⟨?_,?_,?_⟩
  · rw [hp,Matrix.mul_assoc]
    simpa only [one_mul] using rect_mul_bound F (Fᴴ*inverseUnbalanced n M B) 1 _ hFn hr
  · rw [hp,← Matrix.mul_assoc]
    simpa only [mul_one] using rect_mul_bound (inverseUnbalanced n M B*F) Fᴴ _ 1 hc hFh
  · have hid : zeroProjector n*inverseUnbalanced n M B*zeroProjector n=F*B*Fᴴ := by
      rw [hp]
      calc
        _ = F*(Fᴴ*inverseUnbalanced n M B*F)*Fᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [he]
    rw [hid]
    simpa only [one_mul,mul_one] using rect_mul_bound (F*B) Fᴴ (1*12) 1 (rect_mul_bound F B 1 12 hFn hb) hFh

theorem inverse_norm_bound (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hm : ∀ m : Fin n, ‖M^m.val*B‖ ≤ 12) (hR : ∀ j : Fin n, ‖inverseBlock n j M B‖ ≤ r) :
    ‖BalancedGridCertificateCandidate.inverse n M B‖ ≤ r+36*(n : ℝ) := by
  have hz := zero_bounds n hn M B hm
  have hb := inverse_balance_bound n (by omega) (inverseUnbalanced n M B) hz.1 hz.2.1 hz.2.2
  have hQ : ‖fourier (I := I) n‖ ≤ 1 := l2_norm_unitary_le_one (prepareRegister_unitary (qftMatrix_unitary hn))
  have hQh : ‖(fourier (I := I) n)ᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hQ
  have hD : ‖inverseGrid n M B‖ ≤ r := factorialTaylor_select_norm_le _ r hr hR
  have hE : ‖inverseUnbalanced n M B‖ ≤ r := by
    simpa only [FourierResolventCertificateCandidate.inverseUnbalanced,one_mul,mul_one]
      using norm_mul_le_of_le (norm_mul_le_of_le hQ hD) hQh
  exact hb.trans (add_le_add hE le_rfl)

#print axioms zero_bounds
#print axioms inverse_norm_bound
end Qatlib.FourierMomentBoundsCandidate
