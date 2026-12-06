module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangent
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangent
open NormalBasis NormalGram ExactCenterGram
open NormalGram.Seed0 (length)
open FirstTangent (Param jac magnitude)
/-- Abstract transport isolates the residual estimate from all concrete source arrays. -/
theorem use_proposal_error
    (H : H6) (m : Matrix Param Param ℝ) (z : Matrix N Param ℝ) (w : Matrix N K ℝ)
    (U : Matrix Cell Param ℝ) (eq : U=GenericTangent.proposal m z)
    (left : w*normalJac H=1)
    (op : ∀ x, length (w*ᵥx) ≤ (7/4:ℝ)*length x)
    (res : magnitude (jac H*U) ≤ 69/500000) :
    magnitude (GenericTangent.tangent H m w-U) ≤ 242/10^6 := by
  subst U
  have num : (frameBound:ℝ)*(7/4)*(69/500000) ≤ 242/10^6 := by norm_num [frameBound]
  exact (GenericTangent.proposal_error H m z w left (7/4) (69/500000) (by norm_num) op res).trans num

#print axioms use_proposal_error
run_cmd do
  for ax in ← Lean.collectAxioms ``use_proposal_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangent
