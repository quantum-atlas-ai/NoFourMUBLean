module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalBalanceData
public import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalAttenuation

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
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
OQ source-PR candidate. Public rational data construct the stated matrix-macro
factors; sqrt values occur only in the similarity proof. The supplied controlled
source and its physical accuracy remain explicit, with synthesis costs separate.
-/
set_option autoImplicit false
namespace Qatlib.FiniteBalanceFactorsCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral RationalAttenuationCandidate RationalBalanceDataCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A known rational rotation controlled by a public coordinate predicate. -/
noncomputable def factor (cs : ℚ × ℚ) (pick : I → Bool) : Matrix (Bool × I) (Bool × I) ℂ :=
  relabelGate (Equiv.prodComm I Bool)
    (select (fun i : I => if pick i then rotation (cs.1 : ℝ) (cs.2 : ℝ) else 1))

noncomputable def diagonalFactor (c : ℚ) (pick : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if pick i then (c : ℂ) else 1)

theorem factor_unitary (cs : ℚ × ℚ) (hc : cs.1^2+cs.2^2=1) (pick : I → Bool) :
    factor cs pick ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
  apply relabelGate_mem_unitary
  apply select_unitary
  intro i
  split_ifs
  · exact rotation_unitary _ _ (by exact_mod_cast hc)
  · exact Submonoid.one_mem _

theorem factor_corner (cs : ℚ × ℚ) (pick : I → Bool) :
    compress (encodingFiber false) (factor cs pick) (encodingFiber false)=diagonalFactor cs.1 pick := by
  ext i j
  rw [compress_encodingFiber_eq]
  by_cases hij : i=j
  · subst j
    cases hp : pick i <;>
      simp [factor,diagonalFactor,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
        select,rotation,hp]
  · simp [factor,diagonalFactor,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
      select,hij]

theorem factor_encoding (cs : ℚ × ℚ) (hc : cs.1^2+cs.2^2=1) (pick : I → Bool) :
    ProjectedUnitaryEncoding (diagonalFactor cs.1 pick) (factor cs pick)
      (encodingFiber false) (encodingFiber false) :=
  ⟨factor_unitary cs hc pick,encodingFiber_isIsometry _,encodingFiber_isIsometry _,factor_corner cs pick⟩

/-- The parity predicate is public. Both directions use the very same packet. -/
noncomputable def leftFactor (d : Packet) (parity : I → Bool) := factor d.rotation (fun i => !(parity i))
noncomputable def rightFactor (d : Packet) (parity : I → Bool) := factor d.rotation parity

noncomputable def balanceMatrix (c : ℚ) (parity : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if parity i then ((Real.sqrt (c : ℝ))⁻¹ : ℝ) else Real.sqrt (c : ℝ))

noncomputable def inverseBalanceMatrix (c : ℚ) (parity : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if parity i then Real.sqrt (c : ℝ) else ((Real.sqrt (c : ℝ))⁻¹ : ℝ))

theorem balance_diagonals (c : ℚ) (hc : 0 < c) (parity : I → Bool) :
    diagonalFactor c (fun i => !(parity i))=Real.sqrt (c : ℝ) • balanceMatrix c parity ∧
      diagonalFactor c parity=Real.sqrt (c : ℝ) • inverseBalanceMatrix c parity ∧
      balanceMatrix c parity*inverseBalanceMatrix c parity=1 := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hr : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcR
  have hrs := Real.sq_sqrt hcR.le
  have hrC : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrsC : (Real.sqrt (c : ℝ) : ℂ)^2=(c : ℂ) := by exact_mod_cast hrs
  refine ⟨?_,?_,?_⟩
  · ext i j
    by_cases hij : i=j
    · subst j
      cases hp : parity i <;>
        simp [diagonalFactor,balanceMatrix,hp,Matrix.smul_apply,Complex.real_smul,
          hrC,← pow_two,hrsC]
    · simp [diagonalFactor,balanceMatrix,Matrix.smul_apply,hij]
  · ext i j
    by_cases hij : i=j
    · subst j
      cases hp : parity i <;>
        simp [diagonalFactor,inverseBalanceMatrix,hp,Matrix.smul_apply,Complex.real_smul,
          hrC,← pow_two,hrsC]
    · simp [diagonalFactor,inverseBalanceMatrix,Matrix.smul_apply,hij]
  · rw [balanceMatrix,inverseBalanceMatrix,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      cases hp : parity i <;> simp [hp,hr.ne']
    · simp [hij]

noncomputable def factorPair (t : ℚ) (parity : I → Bool) :
    Matrix (Bool × I) (Bool × I) ℂ × Matrix (Bool × I) (Bool × I) ℂ :=
  let d := packet t
  (leftFactor d parity,rightFactor d parity)

theorem finite_factor_consumer (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8) (parity : I → Bool) :
    let d := packet t
    let ρ := Real.sqrt (d.rotation.1 : ℝ)
    let T := balanceMatrix d.rotation.1 parity
    let S := inverseBalanceMatrix d.rotation.1 parity
    ProjectedUnitaryEncoding (ρ • T) (factorPair t parity).1 (encodingFiber false) (encodingFiber false) ∧
      ProjectedUnitaryEncoding (ρ • S) (factorPair t parity).2 (encodingFiber false) (encodingFiber false) ∧
      T*S=1 := by
  dsimp only
  have hd := packet_parameters t ht ht1
  dsimp only at hd
  have hc : (packet t).rotation.1^2+(packet t).rotation.2^2=1 := hd.2.2.2.1
  have hT := balance_diagonals (packet t).rotation.1 hd.1 parity
  have hL := factor_encoding (packet t).rotation hc (fun i => !(parity i))
  have hR := factor_encoding (packet t).rotation hc parity
  rw [hT.1] at hL
  rw [hT.2.1] at hR
  exact ⟨hL,hR,hT.2.2⟩

theorem scale_identity (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8) (parity : I → Bool)
    (N : Matrix I I ℂ) :
    let d := packet t
    let ρ := Real.sqrt (d.rotation.1 : ℝ)
    let T := balanceMatrix d.rotation.1 parity
    let S := inverseBalanceMatrix d.rotation.1 parity
    (d.driftScale : ℝ) • (((ρ • T)*N)*(ρ • S))=T*((d.amplificationScale : ℝ) • N)*S := by
  dsimp only
  have hc : (0 : ℝ) < (packet t).rotation.1 := by exact_mod_cast (packet_parameters t ht ht1).1
  have hr : (Real.sqrt ((packet t).rotation.1 : ℝ))^2=((packet t).rotation.1 : ℝ) :=
    Real.sq_sqrt hc.le
  have ha : ((packet t).driftScale : ℝ)*((packet t).rotation.1 : ℝ)=
      ((packet t).amplificationScale : ℝ) := by exact_mod_cast (packet_scales t).1.symm
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,hr,ha]

#print axioms factor_encoding
#print axioms balance_diagonals
#print axioms finite_factor_consumer
#print axioms scale_identity
end Qatlib.FiniteBalanceFactorsCandidate
