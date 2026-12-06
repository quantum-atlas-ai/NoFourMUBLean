import MUB6Joint.Seed3SharpSourceNorm.W
import MUB6Joint.Seed3FineLeft
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.Fine
open NormalGram (lift)
open NormalGram.Seed0 (Op canonicalLeft length length_nonneg)
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003
open ForcedCompletion.Seed3 (actualH)
open RoundedGramCertificate
local notation "cert" => MUB6Joint.Seed3SharpSourceNorm.W.cert

theorem sharp_w_reference_entry (i : Fin 21) :
    ∀ j : Fin 30, (cert).toCert.numerator i j=wNum i j := by
  fin_cases i <;> decide +kernel

theorem sharp_w_reference : W0=realMatrix (cert).toCert.numerator (cert).toCert.denominator := by
  ext i j
  have d : (cert).toCert.denominator=(2:ℤ)^50 := by decide +kernel
  simp only [W0,lift,Matrix.map_apply,Rat.coe_castHom,wRef,realMatrix,d,sharp_w_reference_entry,
    Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat,Int.cast_pow,Int.cast_ofNat]

theorem sharp_w_bound (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (canonicalLeft (normalJac (actualH h v))) (13684009/10000000) := by
  have ref : Op W0 ((cert).c:ℝ) := by
    rw [sharp_w_reference]
    exact MUB6Joint.Seed3SharpSourceNorm.W.rounded_bound
  have t := NormalGram.FineMatrix.add ref (actual_left_error h v hh hv)
  have eq : W0+(canonicalLeft (normalJac (actualH h v))-W0)=canonicalLeft (normalJac (actualH h v)) := by abel
  rw [eq] at t
  have cost : ((cert).c:ℝ)+(1:ℝ)/10^9=13684009/10000000 := by
    have h : (cert).c+(1:ℚ)/10^9=13684009/10000000 := by decide +kernel
    have t := congrArg (fun q : ℚ => (q:ℝ)) h
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using t
  rw [cost] at t
  exact t

theorem sharp_order_three :
    (13684009/10000000:ℝ)^2*24≤(837971/125000:ℝ)^2 := by norm_num

run_cmd do
  for n in [``sharp_w_reference,``sharp_w_bound,``sharp_order_three] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.Fine
