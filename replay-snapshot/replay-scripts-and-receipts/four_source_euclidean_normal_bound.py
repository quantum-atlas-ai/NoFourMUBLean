from continue_proofs_dec03 import q,t,build
from pathlib import Path
from direct_projected_tube_geometry import audit
s="""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! Uniform error of the fitted Fourier tangent on the four original affine domains.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.FourierTube
open FourierSeedReuse

/-- True centered angular error vector after the specified Fourier tangent is removed. -/
noncomputable def centerError (s : Witness) (f : Fit) : EuclideanSpace ℝ Index :=
  WithLp.toLp 2 (fun x : Index => centered (residual s f).offset x.1 x.2)

/-- Error vector of one source tangent direction after removal of the fitted Fourier direction. -/
noncomputable def directionError (s : Witness) (f : Fit) (k : Fin 4) : EuclideanSpace ℝ Index :=
  WithLp.toLp 2 (fun x : Index => (slopeGap s f k x.1 x.2 : ℝ))

/-- The sum of the center, four directional errors and any allowed original normal error is bounded by 1/50. -/
theorem whole_tube (s : Witness) (f : Fit) (ok : checks s f = true) (w : Fin 4 → ℝ)
    (hw : Real.sqrt (∑ k, w k ^ 2) ≤ s.radius) (e : EuclideanSpace ℝ Index) (he : ‖e‖ ≤ s.normal) :
    ‖centerError s f + (∑ k, w k • directionError s f k) + e‖ ≤ 1/50 := by
  have h := ok
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
  have baseNonneg : 0 ≤ (f.baseError:ℝ) := by exact_mod_cast h.2.1
  have hc : ‖centerError s f‖ ≤ (f.baseError:ℝ) := by
    simpa only [centerError, EuclideanSpace.norm_eq, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
      (Real.sqrt_le_left baseNonneg).mpr (center_sq s f ok)
  have hd (k : Fin 4) : ‖directionError s f k‖ ≤ (f.slopeError k:ℝ) := by
    have hk : 0 ≤ (f.slopeError k:ℝ) := by exact_mod_cast (h.2.2.1 k).1
    simpa only [directionError, EuclideanSpace.norm_eq, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
      (Real.sqrt_le_left hk).mpr (slope_sq s f ok k)
  have wk (k : Fin 4) : |w k| ≤ (s.radius:ℝ) := by
    refine le_trans ?_ hw
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hs : ‖∑ k, w k • directionError s f k‖ ≤ (s.radius:ℝ) * ∑ k, (f.slopeError k:ℝ) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (wk k) (hd k) (norm_nonneg _) ((Real.sqrt_nonneg _).trans hw)
  have budget : (f.baseError:ℝ)+(s.radius:ℝ)*(∑ k, (f.slopeError k:ℝ))+s.normal ≤ 1/50 := by
    simpa only [total,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).mpr h.2.2.2)
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hc hs)) he).trans budget)

namespace Group00

/-- The fitted coefficients in the original Group00 order. -/
def fits : Fin 4 → Fit := ![fit2346,fit2569,fit2598,fit2634]

/-- Uniform 1/50 error for the four published charts in their original gauge-projected phase coordinates. -/
theorem original_tubes (i : Fin 4) :
    let s := (FourierSeedReuse.Group00.records.get i).2.val
    ∀ (w : Fin 4 → ℝ), Real.sqrt (∑ k, w k^2) ≤ s.radius →
      ∀ (e : EuclideanSpace ℝ Index), ‖e‖ ≤ s.normal →
      ‖centerError s (fits i) + (∑ k, w k • directionError s (fits i) k) + e‖ ≤ 1/50 := by
  dsimp only
  intro w hw e he
  refine whole_tube _ _ ?_ w hw e he
  fin_cases i
  · exact valid2346
  · exact valid2569
  · exact valid2598
  · exact valid2634

"""+audit('original_tubes')+'end Group00\nend QatlibOpenQuestions.MUB6.FourierTube\n'
m='QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Affine';d=Path(*m.split('.')).with_suffix('.lean')
for f in [q/d,t/'fourier-tube-original-normal-data/Affine.lean']:
 if f.is_file():assert f.read_text()==s
 else:f.write_text(s)
build('fourier-source-tube-entire-real-domain',q,[m],6)
