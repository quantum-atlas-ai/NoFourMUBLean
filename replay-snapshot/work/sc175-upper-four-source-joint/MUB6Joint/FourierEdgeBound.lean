import MUB6Joint.FourierEdgeNormal
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeData
import NoFourMUBs.X.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Use the published Fourier tangent frame and graph constants in the physical normal bound. -/
namespace MUB6Joint.FourierEdgeBound
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open FourierEdgeNormal (frame normal_gap)
open QatlibOpenQuestions.MUB6.FourierNormalSpectrum

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

private theorem mode_change : ∀ a b : I6,
    mode (tangent 0) (ix a, ix b) = X.vz 2 a b + X.vz 3 a b ∧
    3 * mode (tangent 1) (ix a, ix b) = X.vz 3 a b - X.vz 2 a b ∧
    mode (tangent 2) (ix a, ix b) = X.vz 0 a b + X.vz 1 a b ∧
    3 * mode (tangent 3) (ix a, ix b) = X.vz 1 a b - X.vz 0 a b := by
  decide +kernel

private theorem mode0 (a b : I6) :
    frame 0 a b = 6 * X.V 2 a b + 6 * X.V 3 a b := by
  have h := congrArg (fun c : ℤ => (c : ℝ)) (mode_change a b).1
  push_cast at h
  change (mode (tangent 0) (ix a, ix b) : ℝ) = 6 * ((X.vz 2 a b : ℝ) / 6) +
    6 * ((X.vz 3 a b : ℝ) / 6)
  linarith only [h]

private theorem mode1 (a b : I6) :
    frame 1 a b = 2 * X.V 3 a b + (-2) * X.V 2 a b := by
  have h := congrArg (fun c : ℤ => (c : ℝ)) (mode_change a b).2.1
  push_cast at h
  change (mode (tangent 1) (ix a, ix b) : ℝ) = 2 * ((X.vz 3 a b : ℝ) / 6) +
    (-2) * ((X.vz 2 a b : ℝ) / 6)
  linarith only [h]

private theorem mode2 (a b : I6) :
    frame 2 a b = 6 * X.V 0 a b + 6 * X.V 1 a b := by
  have h := congrArg (fun c : ℤ => (c : ℝ)) (mode_change a b).2.2.1
  push_cast at h
  change (mode (tangent 2) (ix a, ix b) : ℝ) = 6 * ((X.vz 0 a b : ℝ) / 6) +
    6 * ((X.vz 1 a b : ℝ) / 6)
  linarith only [h]

private theorem mode3 (a b : I6) :
    frame 3 a b = 2 * X.V 1 a b + (-2) * X.V 0 a b := by
  have h := congrArg (fun c : ℤ => (c : ℝ)) (mode_change a b).2.2.2
  push_cast at h
  change (mode (tangent 3) (ix a, ix b) : ℝ) = 2 * ((X.vz 1 a b : ℝ) / 6) +
    (-2) * ((X.vz 0 a b : ℝ) / 6)
  linarith only [h]

private theorem linear_pair (ν : RMat6) (k l : Fin 4) (c d : ℝ) :
    (∑ a, ∑ b, (c * X.V k a b + d * X.V l a b) * ν a b) =
      c * (∑ a, ∑ b, X.V k a b * ν a b) + d * (∑ a, ∑ b, X.V l a b * ν a b) := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Orthogonality to the released tangent frame removes all four horizontal Fourier zero modes. -/
theorem original_frame (ν : RMat6) (hν : IsHorizontal ν)
    (perp : ∀ k, ∑ a, ∑ b, X.V k a b * ν a b = 0) :
    Real.sqrt 3 * frob ν ≤ outNorm (Jac F6phase ν) := by
  apply normal_gap ν hν
  intro k
  fin_cases k
  · simp [mode0, linear_pair, perp]
  · simp [mode1, linear_pair, perp]
  · simp [mode2, linear_pair, perp]
  · simp [mode3, linear_pair, perp]

/-- Exact dyadic radius of the published F6-012 graph. -/
noncomputable def graphRadius : ℝ := (QatlibOpenQuestions.MUB6.FourierEdgeData.graphRadius : ℝ)

/-- Exact dyadic lower bound used by the published F6-012 graph. -/
noncomputable def graphSigma : ℝ := (QatlibOpenQuestions.MUB6.FourierEdgeData.graphSigma : ℝ)

/-- The published graph radius fits the derivative stability threshold. -/
theorem graph_margin : 2 * Real.sqrt 3 * graphRadius < graphSigma := by
  have root : Real.sqrt 3 < (7 / 4 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  calc
    _ ≤ 2 * (7 / 4 : ℝ) * graphRadius :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root.le (by norm_num))
        (by norm_num [graphRadius, QatlibOpenQuestions.MUB6.FourierEdgeData.graphRadius])
    _ < _ := by norm_num [graphRadius, graphSigma, QatlibOpenQuestions.MUB6.FourierEdgeData.graphRadius,
      QatlibOpenQuestions.MUB6.FourierEdgeData.graphSigma]

/-- The published normal bound applies to the original phase center and tangent frame. -/
theorem published_bound (ν : RMat6) (hν : IsHorizontal ν)
    (perp : ∀ k, ∑ a, ∑ b, X.V k a b * ν a b = 0) :
    graphSigma * frob ν ≤ outNorm (Jac F6phase ν) := by
  have est : graphSigma ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num [graphSigma, QatlibOpenQuestions.MUB6.FourierEdgeData.graphSigma])
  have hpos : 0 ≤ frob ν := by rw [frob_eq_sqrt]; exact Real.sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_right est hpos).trans (original_frame ν hν perp)

#print axioms graph_margin
#print axioms published_bound
run_cmd do
  for decl in #[``graph_margin, ``published_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.FourierEdgeBound
