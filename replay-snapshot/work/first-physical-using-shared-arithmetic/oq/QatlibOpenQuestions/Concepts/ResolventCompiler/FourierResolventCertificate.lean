module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RootResolventMoments
public import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
public import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
public import Qatlib.Concepts.CopyEvolution.Discriminate.ParallelQSVT

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Exact ideal grid inverses and their positive
Fourier zero corner, derived from one inverse of I-M^n. The matrix
certificate is proof data, not an implementation or a new source oracle. -/
set_option autoImplicit false
namespace Qatlib.FourierResolventCertificateCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FiniteRootPolynomialCandidate RootResolventMomentsCandidate
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def fourier (n : ℕ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  prepareRegister (QFTMatrix n)

theorem fourier_zero (n : ℕ) (hn : 0 < n) (V : Fin n → Matrix I I ℂ) :
    compress (encodingFiber (⟨0,hn⟩ : Fin n))
      (fourier n*select V*(fourier (I := I) n)ᴴ) (encodingFiber (⟨0,hn⟩ : Fin n))=
      (n : ℂ)⁻¹ • ∑ j : Fin n, V j := by
  let F : Matrix (Fin n × I) I ℂ := encodingFiber (⟨0,hn⟩ : Fin n)
  have hf : F=prepareLift (Ket (⟨0,hn⟩ : Fin n)) := by
    ext ⟨j,i⟩ k
    by_cases hik : i=k <;> simp [F,encodingFiber,prepareLift,Ket,hik]
  have ha : (fourier (I := I) n)ᴴ*F=prepareLift (fun _ : Fin n => (Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
    have hq : (fourier (I := I) n)ᴴ=prepareRegister (QFTMatrix n)ᴴ := by
      simp [fourier,prepareRegister,Matrix.conjTranspose_kronecker]
    rw [hq,hf,prepareRegister_mul_prepareLift]
    apply congrArg prepareLift
    funext j
    simp [Matrix.mulVec,dotProduct,Ket,Matrix.conjTranspose_apply,qftMatrix_apply]
  have hc : compress F (fourier n*select V*(fourier (I := I) n)ᴴ) F=
      compress ((fourier (I := I) n)ᴴ*F) (select V) ((fourier (I := I) n)ᴴ*F) := by
    simp only [compress,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  change compress F _ F=_
  rw [hc,ha,prepare_select_compress]
  simp only [lcuMatrix,RCLike.star_def,map_inv₀,Complex.conj_ofReal,inv_sqrt_mul_inv_sqrt hn,
    Finset.smul_sum]

noncomputable def grid (n : ℕ) (M : Matrix I I ℂ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  select (fun j => 1-rootPhase n j • M)

noncomputable def inverseGrid (n : ℕ) (M B : Matrix I I ℂ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  select (fun j => inverseBlock n j M B)

theorem grid_inverse_pair (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ)
    (hB : (1-M^n)*B=1) : grid n M*inverseGrid n M B=1 ∧ inverseGrid n M B*grid n M=1 := by
  have h (j : Fin n) := inverse_pair n hn j M B hB
  constructor
  · rw [grid,inverseGrid,parallel_select_mul]
    simp only [(h _).1,parallel_select_one]
  · rw [grid,inverseGrid,parallel_select_mul]
    simp only [(h _).2,parallel_select_one]

noncomputable def unbalanced (n : ℕ) (M : Matrix I I ℂ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  fourier n*grid n M*(fourier n)ᴴ

noncomputable def inverseUnbalanced (n : ℕ) (M B : Matrix I I ℂ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  fourier n*inverseGrid n M B*(fourier n)ᴴ

theorem unbalanced_inverse_pair (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ)
    (hB : (1-M^n)*B=1) :
    unbalanced n M*inverseUnbalanced n M B=1 ∧ inverseUnbalanced n M B*unbalanced n M=1 := by
  have hu : fourier (I := I) n ∈ Matrix.unitaryGroup _ ℂ := prepareRegister_unitary (qftMatrix_unitary hn)
  have hq : (fourier (I := I) n)ᴴ*fourier n=1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hq' : fourier (I := I) n*(fourier n)ᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hu
  have hd := grid_inverse_pair n hn M B hB
  have hp : unbalanced n M*inverseUnbalanced n M B=1 := by
    calc
      _ = fourier n*(grid n M*((fourier n)ᴴ*fourier (I := I) n)*inverseGrid n M B)*(fourier n)ᴴ := by
        simp only [unbalanced,inverseUnbalanced,Matrix.mul_assoc]
      _ = _ := by rw [hq,Matrix.mul_one,hd.1,Matrix.mul_one,hq']
  exact ⟨hp,_root_.mul_eq_one_comm.mp hp⟩

theorem inverse_zero_corner (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) :
    compress (encodingFiber (⟨0,hn⟩ : Fin n)) (inverseUnbalanced n M B)
      (encodingFiber (⟨0,hn⟩ : Fin n))=B := by
  rw [inverseUnbalanced,inverseGrid,fourier_zero n hn,zero_moment n hn]

#print axioms fourier_zero
#print axioms unbalanced_inverse_pair
#print axioms inverse_zero_corner
end Qatlib.FourierResolventCertificateCandidate
