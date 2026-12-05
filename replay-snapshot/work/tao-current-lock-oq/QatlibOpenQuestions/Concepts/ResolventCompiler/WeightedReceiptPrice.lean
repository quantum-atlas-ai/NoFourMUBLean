module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentSequentialRecords

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A declared per-attempt price combines the
actual source, input and known-word counters with explicit fixed public
fees. Expectation is taken on all receipts, without conditioning on
acceptance. The weights declare a resource model, not free synthesis. -/
set_option autoImplicit false
namespace Qatlib.WeightedReceiptPriceCandidate
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw InstrumentSequentialRecordsCandidate
open scoped ENNReal

variable {L : Type}

def price (fee cq cv cg : ℕ) (q v g : L → ℕ) (l : L) : ℕ :=
  fee+cq*q l+cv*v l+cg*g l

theorem expectation_mul (p : PMF L) (a : ℝ≥0∞) (f : L → ℝ≥0∞) :
    expectation p (fun l => a*f l)=a*expectation p f := by
  rw [expectation,expectation,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  ring

theorem expected (p : PMF L) (fee cq cv cg : ℕ) (q v g : L → ℕ) :
    expectedCost (chargeOutcome p (price fee cq cv cg q v g))=
      fee+(cq : ℝ≥0∞)*expectedCost (chargeOutcome p q)+
        (cv : ℝ≥0∞)*expectedCost (chargeOutcome p v)+(cg : ℝ≥0∞)*expectedCost (chargeOutcome p g) := by
  simp only [chargeOutcome,expectedCost,expectation_map,price,Nat.cast_add,Nat.cast_mul,
    expectation_add,expectation_const,expectation_mul]

theorem bounded (fee cq cv cg : ℕ) (q v g : L → ℕ) (Q V G : ℕ)
    (hQ : ∀ l, q l ≤ Q) (hV : ∀ l, v l ≤ V) (hG : ∀ l, g l ≤ G) (l : L) :
    price fee cq cv cg q v g l ≤ fee+cq*Q+cv*V+cg*G := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left cq (hQ l)) fee)
    (Nat.mul_le_mul_left cv (hV l))) (Nat.mul_le_mul_left cg (hG l))

theorem window_bounds (m₁ m₂ m₃ q₀ g₀ : ℕ) (k₁ : Fin m₁) (k₂ : Fin m₂) (k₃ : Fin m₃)
    (q v g : ℕ) (hq : q=(2*k₃.val+1)*((2*k₂.val+1)*q₀))
    (hv : v=(2*k₃.val+1)*((2*k₂.val+1)*(2*k₁.val+1)))
    (hg : g+1=(2*k₃.val+1)*((2*k₂.val+1)*(g₀+8*k₁.val+3+3)+3)) :
    q ≤ 2*m₃*(2*m₂*q₀) ∧ v ≤ 2*m₃*(2*m₂*(2*m₁)) ∧
      g ≤ 2*m₃*(2*m₂*(g₀+8*m₁+6)+3) := by
  have h₁ : 2*k₁.val+1 ≤ 2*m₁ := by omega
  have h₂ : 2*k₂.val+1 ≤ 2*m₂ := by omega
  have h₃ : 2*k₃.val+1 ≤ 2*m₃ := by omega
  have hbase : g₀+8*k₁.val+3+3 ≤ g₀+8*m₁+6 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [hq]
    exact Nat.mul_le_mul h₃ (Nat.mul_le_mul_right q₀ h₂)
  · rw [hv]
    exact Nat.mul_le_mul h₃ (Nat.mul_le_mul h₂ h₁)
  · have h := Nat.mul_le_mul h₃ (Nat.add_le_add_right (Nat.mul_le_mul h₂ hbase) 3)
    rw [← hg] at h
    exact (Nat.le_succ g).trans h

#print axioms expected
#print axioms bounded
#print axioms window_bounds
end Qatlib.WeightedReceiptPriceCandidate
