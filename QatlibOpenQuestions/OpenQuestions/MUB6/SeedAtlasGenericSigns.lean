module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalSignatures
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric Set ComplexConjugate

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericSigns
open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine Neighborhood Orientation SideGram SpecifiedSides PublishedSide
open SignatureContinuation GramContinuation ObservedSides

private theorem positive_persists (r : ℝ) (hr : 0 ≤ r) (f : ParameterSpace → ℝ)
    (hf : ContinuousOn f (closedBall 0 r)) (h0 : 0 < f 0)
    (away : ∀ p ∈ closedBall 0 r, f p ≠ 0) : ∀ p ∈ closedBall 0 r, 0 < f p := by
  have in0 : (0:ParameterSpace) ∈ closedBall 0 r := mem_closedBall_self hr
  have connected : IsPreconnected (closedBall (0:ParameterSpace) r) :=
    (convex_closedBall (0:ParameterSpace) r).isPreconnected
  intro p hp
  by_contra! notpos
  obtain ⟨q,hq,atq⟩ := connected.intermediate_value hp in0 hf
    (show (0:ℝ) ∈ Icc (f p) (f 0) from ⟨notpos,h0.le⟩)
  exact away q hq atq

theorem orientation_of_center_signs (r : ℝ) (rnonneg : 0 ≤ r) (θ : ParameterSpace → Fin 4 → ℝ) (horizontalBranch verticalBranch : ParameterSpace→Space)
    (strict : ∀p∈(closedBall (0:ParameterSpace) r), 0<strictR (params (θ p)))
    (hc : ContinuousOn horizontalBranch (closedBall (0:ParameterSpace) r)) (vc : ContinuousOn verticalBranch (closedBall (0:ParameterSpace) r))
    (he : ∀ p∈(closedBall (0:ParameterSpace) r), equations (θ p) (horizontalBranch p)=0)
    (ve : ∀ p∈(closedBall (0:ParameterSpace) r), equations (transposeSeed (θ p)) (verticalBranch p)=0)
    (h0 : 0 < (signature (B (horizontalBranch 0))).im)
    (v0 : (signature (B (verticalBranch 0))).im < 0) :
    ∀ p∈(closedBall (0:ParameterSpace) r), 0<(signature (B (horizontalBranch p))).im ∧ (signature (B (verticalBranch p))).im < 0 := by
  let f (p : ParameterSpace) := -sideImag (horizontalBranch p)
  let g (p : ParameterSpace) := sideImag (verticalBranch p)
  have hh : ContinuousOn f (closedBall (0:ParameterSpace) r) := (sideImag_continuous.comp_continuousOn hc).neg
  have vv : ContinuousOn g (closedBall (0:ParameterSpace) r) := sideImag_continuous.comp_continuousOn vc
  have a0 : 0<f 0 := by
    change 0 < -sideImag _
    rw [sideImag_eq,neg_neg]
    exact h0
  have b0 : 0<g 0 := by
    change 0 < sideImag _
    rw [sideImag_eq,neg_pos]
    exact v0
  have far (p : ParameterSpace) (hp : p∈(closedBall (0:ParameterSpace) r)) : f p ≠ 0 ∧ g p ≠ 0 := by
    let ρ:=params (θ p)
    have unit (j) : Complex.normSq (ρ j)=1 := by simp [ρ,params,cis,Complex.normSq_eq_norm_sq]
    have one : 0<strictR ρ := strict p hp
    have two : 0<strictR (swapSeed ρ) := by rw [strict_transpose _ unit]; exact one
    have both := And.intro one two
    let h:=horizontalBranch p
    let v:=verticalBranch p
    have hm : Matches ρ (firstRow h) (secondRow h) := matches_of_zero (he p hp)
    have vm : Matches (swapSeed ρ) (firstRow v) (secondRow v) := by
      have m:=matches_of_zero (ve p hp)
      rw [transposed_params] at m
      exact m
    have sqh:=signature_square (rows_unit h).1 (rows_unit h).2 hm both.1
    have sqv:=signature_square (rows_unit v).1 (rows_unit v).2 vm both.2
    constructor
    · intro zero
      have hz : (TS (firstRow h) (secondRow h)).im = 0 := by
        exact neg_eq_zero.mp (show -sideImag h = 0 from zero)
      rw [hz] at sqh
      norm_num at sqh
      linarith only [both.1, sqh]
    · intro zero
      have hz : (TS (firstRow v) (secondRow v)).im = 0 := zero
      rw [hz] at sqv
      norm_num at sqv
      linarith only [both.2, sqv]
  intro p hp
  have left:=positive_persists r rnonneg f hh a0 (fun i hi => (far i hi).1) p hp
  have right:=positive_persists r rnonneg g vv b0 (fun i hi => (far i hi).2) p hp
  change 0 < -sideImag _ at left
  change 0 < sideImag _ at right
  rw [sideImag_eq,neg_neg] at left
  rw [sideImag_eq] at right
  exact ⟨left,by linarith only [right]⟩

theorem physical_signatures (r : ℝ) (hr : 0 ≤ r) (θ : ParameterSpace → Fin 4 → ℝ)
    (strict : ∀ p∈closedBall 0 r, 0 < strictR (params (θ p))) (q : ParameterSpace → Phase) (cont : ContinuousOn q (closedBall (0:ParameterSpace) r))
    (gramian : ∀ p∈(closedBall (0:ParameterSpace) r), gram (q p) = (6 : ℂ) • (1 : CM))
    (seed : ∀ p∈(closedBall (0:ParameterSpace) r), ∀ i, cis (θ p i) =
      cis (SourceChartCoordinates.seedRead i (q p)))
    (center : 0 < (sourcePsi (upperRight (q 0))).im ∧ (sourcePsi (lowerLeft (q 0))).im < 0) :
    ∀ p∈(closedBall (0:ParameterSpace) r), 0 < (sourcePsi (upperRight (q p))).im ∧ (sourcePsi (lowerLeft (q p))).im < 0 := by
  let h (p : ParameterSpace) := side (q p)
  let v (p : ParameterSpace) := side (q p)ᵀ
  have hc : ContinuousOn h (closedBall (0:ParameterSpace) r) := continuous_side.comp_continuousOn cont
  have tr : Continuous (fun a : Phase => aᵀ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_apply_apply j i
  have vc : ContinuousOn v (closedBall (0:ParameterSpace) r) := continuous_side.comp_continuousOn (tr.comp_continuousOn cont)
  have s (p) (hp : p∈(closedBall (0:ParameterSpace) r)) := both (q p) _ (gramian p hp)
    (fun i => (seed p hp i).trans (congrArg cis (corner_eq_source (q p) i).symm))
  rw [upperRight_eq,lowerLeft_eq,sourcePsi_horizontal,sourcePsi_vertical] at center
  intro p hp
  rw [upperRight_eq,lowerLeft_eq,sourcePsi_horizontal,sourcePsi_vertical]
  exact orientation_of_center_signs r hr θ h v strict
    hc vc (fun x hx => (s x hx).1) (fun x hx => (s x hx).2) center.1 center.2 p hp

theorem physical_representative (q : Phase) (t : Fin 4 → ℝ)
    (g : gram q = (6:ℂ) • (1:CM))
    (seed : ∀ i, cis (t i) = cis (SourceChartCoordinates.seedRead i q))
    (sig : 0 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < 0) :
    (∀ i j, Complex.normSq (phaseMatrix6 (gauge q) i j)=1) ∧
    gram (gauge q) = (6:ℂ) • (1:CM) ∧
    (∀ i, phaseMatrix6 (gauge q) 0 i = 1 ∧ phaseMatrix6 (gauge q) i 0 = 1) ∧
    (phaseMatrix6 (gauge q)).submatrix front front = E t ∧
    (0 < (sourcePsi (upperRight q)).im ∧ (sourcePsi (lowerLeft q)).im < 0) ∧
    ∃ r c : Fin 6 → ℂ, (∀ i, Complex.normSq (r i)=1) ∧ (∀ j, Complex.normSq (c j)=1) ∧
      ∀ i j, phaseMatrix6 q i j = r i * phaseMatrix6 (gauge q) i j * c j := by
  refine ⟨?_,gauge_gram q g,axes q,?_,sig,
    row_column_witness q⟩
  · intro i j
    simp [phaseMatrix6,cis,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  · exact (seed_block q t (fun i => (seed i).trans (congrArg cis (corner_eq_source q i).symm))).symm


#print axioms physical_signatures
#print axioms physical_representative
run_cmd do
  for decl in [``physical_signatures, ``physical_representative] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.GenericSigns
