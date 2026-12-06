import MUB6Joint.Mixed.PhysicalAffineCap
import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineApproxGram
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps.LeadingT1
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas

inductive Operation
  | id | conj | transpose | conjTranspose
  deriving DecidableEq

def piLower : ℚ := 314159265358979323846 / 10^20
def piUpper : ℚ := 314159265358979323847 / 10^20
noncomputable def piWeight : ℝ := (Real.pi - (piLower : ℝ)) * 10^20

theorem pi_interval : (0 ≤ piWeight ∧ piWeight ≤ 1) ∧
    (1-piWeight)*(piLower : ℝ) + piWeight*(piUpper : ℝ) = Real.pi := by
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  unfold piWeight piLower piUpper
  push_cast
  constructor
  · constructor <;> linarith
  · ring

structure TransferGroup where
  seed : ℕ
  group : ℕ
  target : ℕ
  op : Operation
  rows : Fin 3 → Fin 3
  cols : Fin 3 → Fin 3
  winding : Fin 4 → ℤ
  originalChart : RationalChart
  targetChart : RationalChart
  lowerMap : Fin 4 → Fin 5 → ℚ
  upperMap : Fin 4 → Fin 5 → ℚ

def phaseRow : Fin 4 → Fin 3 := ![1,1,2,2]
def phaseCol : Fin 4 → Fin 3 := ![1,2,1,2]

/-- Coefficient of the kth original phase in one permuted leading entry. -/
def TransferGroup.entryCoeff (g : TransferGroup) (i j : Fin 3) (k : Fin 4) : ℤ :=
  let pair := match g.op with
    | .id | .conj => (g.rows i, g.cols j)
    | .transpose | .conjTranspose => (g.cols j, g.rows i)
  if pair = (phaseRow k, phaseCol k) then
    match g.op with
    | .conj | .conjTranspose => -1
    | .id | .transpose => 1
  else 0

/-- The ordered leading 3×3 corner after subtracting its first row and first column. -/
def TransferGroup.cornerMap (g : TransferGroup) (i k : Fin 4) : ℤ :=
  g.entryCoeff (phaseRow i) (phaseCol i) k - g.entryCoeff (phaseRow i) 0 k -
    g.entryCoeff 0 (phaseCol i) k + g.entryCoeff 0 0 k

def TransferGroup.sourceChart (g : TransferGroup) : RationalChart :=
  { center := fun i => ∑ k, (g.cornerMap i k : ℚ) * g.originalChart.center k
    frame := fun i j => ∑ k, (g.cornerMap i k : ℚ) * g.originalChart.frame k j
    radius := g.originalChart.radius
    orientation := match g.op with
      | .id | .conjTranspose => g.originalChart.orientation
      | .conj | .transpose => -g.originalChart.orientation }

def TransferGroup.sourceAt (g : TransferGroup) (πq : ℚ) (i : Fin 4) (j : Fin 5) : ℚ :=
  if h : j.val < 4 then g.sourceChart.radius * g.sourceChart.frame i ⟨j.val,h⟩
  else g.sourceChart.center i - g.targetChart.center i + 2*πq*(g.winding i : ℚ)

/-- The two target affine charts have the same linear columns and the prescribed winding. -/
def TransferGroup.Check (g : TransferGroup) : Prop :=
  (∀ i j, g.rows i = g.rows j → i=j) ∧ (∀ i j, g.cols i = g.cols j → i=j) ∧
  g.sourceChart.orientation = g.targetChart.orientation ∧
  0 < g.sourceChart.radius ∧ 0 < g.targetChart.radius ∧
  (∀ i j, g.targetChart.column g.lowerMap i j = g.sourceAt piLower i j) ∧
  (∀ i j, g.targetChart.column g.upperMap i j = g.sourceAt piUpper i j)

instance (g : TransferGroup) : Decidable g.Check := by
  unfold TransferGroup.Check
  infer_instance

structure GramWitness where
  factor : Fin 5 → Fin 5 → ℚ
  m : ℚ
  lam : ℚ
  s : ℚ
  δ : ℚ

structure Row where
  geometry : TransferGroup
  capIndex : ℕ
  physicalCap : Cap
  lower : GramWitness
  upper : GramWitness

abbrev Row.cornerMap (r : Row) := r.geometry.cornerMap
abbrev Row.originalChart (r : Row) := r.geometry.originalChart

def Row.normal (r : Row) : Fin 5 → ℚ :=
  ![(r.physicalCap.a:ℚ),r.physicalCap.b,r.physicalCap.c,r.physicalCap.d,
    -(r.physicalCap.num:ℚ)/(r.physicalCap.den:ℚ)]

noncomputable def Row.charted (r : Row) : ChartedEntry :=
  let g := r.geometry
  ⟨g.seed,r.capIndex,g.group,g.target,g.winding,r.normal,
   g.sourceChart,g.targetChart,g.lowerMap,g.upperMap,piWeight⟩

def GramWitness.Check (w : GramWitness) (k : Fin 4 → Fin 5 → ℚ) (a : Fin 5 → ℚ) :=
  ApproxGramCheck k w.factor (fun _ => 1) a w.m w.lam w.s w.δ

instance (w : GramWitness) (k : Fin 4 → Fin 5 → ℚ) (a : Fin 5 → ℚ) : Decidable (w.Check k a) := by
  unfold GramWitness.Check
  infer_instance

def Row.CapCheck (r : Row) : Prop :=
  0 < r.physicalCap.den ∧
  (∀ i : Fin 4, r.normal i.castSucc =
    ![(r.physicalCap.a:ℚ),r.physicalCap.b,r.physicalCap.c,r.physicalCap.d] i) ∧
  -(r.normal 4)*r.physicalCap.den = r.physicalCap.num

instance (r : Row) : Decidable r.CapCheck := by
  unfold Row.CapCheck
  infer_instance

def Row.Check (r : Row) : Prop :=
  r.CapCheck ∧ r.lower.Check r.geometry.lowerMap r.normal ∧
    r.upper.Check r.geometry.upperMap r.normal

theorem Row.named (r : Row) (h : r.Check) : NamesCap r.charted r.physicalCap := h.1

theorem Row.valid (r : Row) (geometry : r.geometry.Check) (checked : r.Check) :
    r.charted.Valid := by
  let g := r.geometry
  obtain ⟨_,_,ori,rs,rt,lo,hi⟩ := geometry
  refine ⟨ori,rs,rt,?_,?_⟩
  · intro i j
    have hl := congrArg (fun t : ℚ => (t : ℝ)) (lo i j)
    have hu := congrArg (fun t : ℚ => (t : ℝ)) (hi i j)
    change (1-piWeight)*(g.targetChart.column g.lowerMap i j : ℝ) +
      piWeight*(g.targetChart.column g.upperMap i j : ℝ) = r.charted.sourceColumn i j
    rw [hl,hu]
    by_cases hj : j.val < 4
    · simp only [TransferGroup.sourceAt, ChartedEntry.sourceColumn, Row.charted, hj, dite_true]
      ring
    · simp only [TransferGroup.sourceAt, ChartedEntry.sourceColumn, Row.charted, hj, dite_false,
        Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast]
      rw [←pi_interval.2]
      ring
  · intro z hz hone hcap
    change 0 ≤ ∑ i, (r.normal i : ℝ)*z i at hcap
    exact interpolate_inside _ _ pi_interval.1.1 pi_interval.1.2
      (transfer_of_approx_rat _ _ _ _ _ _ _ _ checked.2.1 z hz hone hcap)
      (transfer_of_approx_rat _ _ _ _ _ _ _ _ checked.2.2 z hz hone hcap)

/-- The rounded endpoint checks place the redephased cap hit strictly inside the named target. -/
theorem Row.interior (r : Row) (hg : r.geometry.Check) (hc : r.Check)
    {w : Fin 4 → ℝ} (hs : Real.sqrt (∑ i, w i^2) = (r.originalChart.radius : ℝ))
    (hit : r.physicalCap.Hits (r.originalChart.radius : ℝ) w) :
    ∃ u : Fin 4 → ℝ, Real.sqrt (∑ i, u i^2) < (r.geometry.targetChart.radius : ℝ) ∧
      ∀ i, (r.geometry.targetChart.center i : ℝ) + (∑ j, (r.geometry.targetChart.frame i j : ℝ)*u j) =
        (r.geometry.sourceChart.center i : ℝ) + (∑ j, (r.geometry.sourceChart.frame i j : ℝ)*w j) +
          2*Real.pi*(r.geometry.winding i : ℝ) :=
  physical_interior (r.valid hg hc) (r.named hc) hs hit

#print axioms Row.interior
#print axioms Row.valid
#print axioms Row.named
run_cmd do
  for decl in [``Row.valid,``Row.named,``Row.interior] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end MUB6Joint.MixedFourier.AffineCaps.LeadingT1
