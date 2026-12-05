import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransferShards
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapBounds
import NoFourMUBs.SeedAtlas.EdgeXAtlas
import Lean.Util.CollectAxioms

/-! Consume polar sphere coverage and same-corner affine witnesses in the original C2 boundary fields. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PolarTransfers
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- The actual centre, frame, radius and signed orientation of an original ball. -/
structure ChartMatch (chart : RationalChart) (ball : SeedBallCert) : Prop where
  center : ∀ i, (chart.center i:ℝ) = ball.theta0 i
  frame : ∀ i j, (chart.frame i j:ℝ) = ball.Mth i j
  radius : (chart.radius:ℝ) = ball.r
  orientation : chart.orientation = (ball.o:ℤ)

/-- These rational equalities bind the affine witness's five coordinates to the cap used in coverage. -/
structure CapMatch (a : ChartedEntry) (c : Cap) : Prop where
  positive : 0 < c.den
  direction : ∀ i : Fin 4, a.normal i.castSucc = ((![c.a,c.b,c.c,c.d] i:ℤ):ℚ)
  height : -a.normal 4 = (c.num:ℚ)/c.den

private theorem cap_units {a : ChartedEntry} {c : Cap} {r : ℝ} {w : Fin 4 → ℝ}
    (data : CapMatch a c) (hr : 0 < r) (hit : c.Hits r w) :
    -(a.normal 4:ℝ) ≤ ∑ i : Fin 4, (a.normal i.castSucc:ℝ)*(w i/r) := by
  have h : -(a.normal 4:ℝ) = (c.num:ℝ)/c.den := by exact_mod_cast data.height
  rw [h,div_le_iff₀ (by exact_mod_cast data.positive : 0 < (c.den:ℝ))]
  apply (mul_le_mul_iff_of_pos_right hr).mp
  have lin : (∑ i : Fin 4, (a.normal i.castSucc:ℝ)*(w i/r)) * r =
      c.a*w 0+c.b*w 1+c.c*w 2+c.d*w 3 := by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc,div_mul_cancel₀ _ hr.ne',data.direction]
    simp [Fin.sum_univ_four,add_assoc]
  rw [mul_right_comm _ (c.den:ℝ) r,lin,mul_comm _ (c.den:ℝ)]
  exact hit

/-- A checked T0 chart gives the native target, including its integer winding, on the entire physical cap. -/
theorem same_corner {σ ι κ : Type} (S : σ → SeedBallCert) (A : ι → RecordCert) (E : κ → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j l : σ) (a : ChartedEntry) (c : Cap) (valid : a.Valid)
    (source : ChartMatch a.sourceChart (S j)) (target : ChartMatch a.targetChart (S l))
    (cap : CapMatch a c) (w : Fin 4 → ℝ) (hit : c.Hits (S j).r w) (sphere : wnorm w=(S j).r) :
    SeedTargetEHolds S A E j (.seed (.t0 l a.winding)) w := by
  have hr : 0 < (S j).r := by rw [← source.radius]; exact_mod_cast valid.2.1
  let x := fun i => w i/(S j).r
  have norm : ∑ i, (w i)^2 = (S j).r^2 := by
    rw [← sphere,wnorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have unit : ∑ i, (x i)^2 = 1 := by
    simp only [x,div_pow,← Finset.sum_div,norm,div_self (pow_ne_zero _ hr.ne')]
  obtain ⟨u,hu,eqn⟩ := a.target_interior valid x unit (cap_units cap hr hit)
  constructor
  · apply Units.ext
    exact target.orientation.symm.trans (valid.1.symm.trans source.orientation)
  refine ⟨u,hu.trans_eq target.radius,?_⟩
  funext i
  have h := eqn i
  simp_rw [target.center,target.frame,source.center,source.frame,source.radius] at h
  have scale (p : Fin 4) : (S j).r*x p = w p := by rw [mul_comm,div_mul_cancel₀ _ hr.ne']
  simpa only [SeedBallCert.θ,Pi.add_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,scale] using h

/-- The generated polar theorem supplies exactly the sphere cover requested by a seed boundary. -/
noncomputable def boundary {σ ι κ : Type} (S : σ → SeedBallCert) (A : ι → RecordCert) (E : κ → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j : σ) {m : ℕ} (caps : Fin m → Cap) (hr : 0 < (S j).r)
    (cover : ∀ {r : ℝ}, 0 < r → ∀ {w : Fin 4 → ℝ}, Real.sqrt (∑ k, (w k)^2) = r →
      ∃ b, (caps b).Hits r w)
    (tgt : Fin m → SeedTargetE σ ι κ)
    (transfer : ∀ b w, (caps b).Hits (S j).r w → wnorm w = (S j).r → SeedTargetEHolds S A E j (tgt b) w) :
    SeedBoundaryCoverE S A E j where
  β := Fin m
  box b := {w | (caps b).Hits (S j).r w}
  tgt := tgt
  hcover _ hw := cover hr hw
  htransfer b w hw hs := transfer b w hw hs

#print axioms same_corner
run_cmd do
  for n in #[``same_corner,``boundary] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PolarTransfers
