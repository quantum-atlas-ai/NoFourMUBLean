module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The raw row-difference predictor in the published whole-ball program

The source freezes the complex row weights at its dephased center. Changes of phase
are direct row differences, including in the first column. This gives a constant
center rephasing of the physical Gram entry for every parameter and normal correction.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedProjection
open GramContinuation StoredJacobian PhysicalNormalMap ProjectedPredictor ProjectedGram
open SideGram (cis)

def rowDiff (a : Phase) (p : Fin 15) (k : Fin 6) := a (rows p).1 k-a (rows p).2 k

def rowLinear (p : Fin 15) (k : Fin 6) : Phase →ₗ[ℝ] ℝ where
  toFun A := rowDiff A p k
  map_add' := by intro A B; simp only [rowDiff,Matrix.add_apply]; abel
  map_smul' := by intro r A; simp only [rowDiff,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def rawSlopes (u : Fin 4 → Phase) : Slope := fun p k j => rowDiff (u j) p k
def rawCurvatures (h : Fin 4 → Fin 4 → Phase) : Curvature := fun p k j l => rowDiff (h j l) p k
def rawNormals (d : Fin 21 → Phase) : Normals := fun p k j => rowDiff (d j) p k

theorem phase_delta (q : Phase) (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (x : Coordinates) (p : Fin 15) (k : Fin 6) :
    rowDiff (phaseAt q u h d x) p k =
      rowDiff q p k + shift (rawSlopes u) (rawCurvatures h) (rawNormals d) x p k := by
  change rowLinear p k (phaseAt q u h d x) = _
  simp only [phaseAt,map_add,map_sum,map_smul,smul_eq_mul,shift,velocity,acceleration,rawSlopes,rawCurvatures,rawNormals]
  change rowDiff q p k + (∑ j, x.1 j * rowDiff (u j) p k) +
      (1/2:ℝ)*(∑ j, ∑ l, (x.1 j*x.1 l)*rowDiff (h j l) p k) +
      (∑ j, x.2 j * rowDiff (d j) p k) = _
  simp only [mul_comm,mul_assoc,div_eq_mul_inv]
  ring

private theorem cis_add (a b : ℝ) : cis (a+b)=cis a*cis b := by simp [cis,add_mul,Complex.exp_add]

/-- The factor depends only on the frozen phase matrix. It remains constant when taking derivatives. -/
theorem gramRow_eq (q : Phase) (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (x : Coordinates) (p : Fin 15) :
    gramRow (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals d) x p =
      cis (q (rows p).2 0-q (rows p).1 0) * gram (phaseAt q u h d x) (rows p).1 (rows p).2 := by
  rw [gram_entry,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change cis (angle q p k) * Complex.exp (Complex.I*(shift (rawSlopes u) (rawCurvatures h) (rawNormals d) x p k:ℂ)) =
    cis (q (rows p).2 0-q (rows p).1 0) * cis (rowDiff (phaseAt q u h d x) p k)
  rw [mul_comm Complex.I]
  change cis _*cis _=cis _*cis _
  rw [← cis_add,← cis_add,phase_delta]
  congr 1
  unfold angle rowDiff
  abel

/-- These are the center products used by the source interval tensor computations. -/
theorem frozen_weights (q : Phase) (H : CM) (base : H = phaseMatrix6 q) (first : ∀ i, H i 0=1)
    (p : Fin 15) (k : Fin 6) :
    centerWeights (NormalBasis.horizontal q) p k = H (rows p).1 k * star (H (rows p).2 k) := by
  have hor : angle (NormalBasis.horizontal q) p k=angle q p k := by
    simp only [NormalBasis.horizontal,angle]
    ring
  have unit (i : Fin 6) : cis (q i 0)=1 := by simpa only [base,phaseMatrix6,Matrix.of_apply] using first i
  have e : angle q p k = (q (rows p).1 k-q (rows p).2 k)+(q (rows p).2 0-q (rows p).1 0) := by
    unfold angle
    abel
  rw [centerWeights,hor,e,cis_add,← SideGram.cis_diff,← SideGram.cis_diff,unit,unit,star_one,mul_one,mul_one,base]
  rfl

theorem raw_physical_zero (w : Matrix (Fin 21) (Fin 30) ℝ) (q : Phase) (u : Fin 4 → Phase)
    (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase) (x : Parameters × Normal)
    (hg : gram (phaseAt q u h d (coordinates x)) = (6:ℂ) • (1:CM)) :
    equation w (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals d) x=0 := by
  have zero (p : Fin 15) : gramRow (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals d) (coordinates x) p=0 := by
    rw [gramRow_eq,hg]
    simp [Matrix.smul_apply,different_rows]
  have r : raw w (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals d) (coordinates x)=0 := by
    funext i
    simp [raw,zero]
  simp only [equation,r,map_zero]

inductive RowConvention
  | relativeToFirstColumn
  | direct

def RowConvention.slope : RowConvention → (Fin 4 → Phase) → Slope
  | .relativeToFirstColumn => slopes
  | .direct => rawSlopes

def RowConvention.curvature : RowConvention → (Fin 4 → Fin 4 → Phase) → Curvature
  | .relativeToFirstColumn => curvatures
  | .direct => rawCurvatures

def RowConvention.normal : RowConvention → (Fin 21 → Phase) → Normals
  | .relativeToFirstColumn => normals
  | .direct => rawNormals

theorem RowConvention.physical_zero (s : RowConvention) (w : Matrix (Fin 21) (Fin 30) ℝ) (q : Phase)
    (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase) (x : Parameters × Normal)
    (hg : gram (phaseAt q u h d (coordinates x)) = (6:ℂ) • (1:CM)) :
    equation w (centerWeights q) (s.slope u) (s.curvature h) (s.normal d) x=0 := by
  cases s with
  | relativeToFirstColumn => exact ProjectedGram.physical_zero w q u h d x hg
  | direct => exact raw_physical_zero w q u h d x hg

#print axioms raw_physical_zero
run_cmd do
  for n in [``phase_delta,``gramRow_eq,``frozen_weights,``RowConvention.physical_zero] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedProjection
