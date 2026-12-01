module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramContinuation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalNormalMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Identification of the projected normal equation with the physical phase-matrix Gram map

The row difference removes the first-column phases at the center and on every tangent,
quadratic and normal direction using the same linear map.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedGram
open GramContinuation StoredJacobian PhysicalNormalMap ProjectedPredictor
open SideGram (cis)

def angleLinear (p : Fin 15) (k : Fin 6) : Phase →ₗ[ℝ] ℝ where
  toFun q := angle q p k
  map_add' := by
    intro a b
    simp only [angle, Matrix.add_apply]
    abel
  map_smul' := by
    intro r a
    simp only [angle, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

noncomputable def centerWeights (q : Phase) : Coefficients := fun p k => cis (angle q p k)
def slopes (u : Fin 4 → Phase) : Slope := fun p k j => angle (u j) p k
def curvatures (h : Fin 4 → Fin 4 → Phase) : Curvature := fun p k j l => angle (h j l) p k
def normals (d : Fin 21 → Phase) : Normals := fun p k j => angle (d j) p k

noncomputable def phaseAt (q : Phase) (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (x : Coordinates) : Phase :=
  q + (∑ j, x.1 j • u j) + (1/2:ℝ) • (∑ j, ∑ l, (x.1 j*x.1 l) • h j l) +
    ∑ j, x.2 j • d j

theorem angle_phaseAt (q : Phase) (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (x : Coordinates) (p : Fin 15) (k : Fin 6) :
    angle (phaseAt q u h d x) p k =
      angle q p k + shift (slopes u) (curvatures h) (normals d) x p k := by
  change angleLinear p k (phaseAt q u h d x) = _
  simp only [phaseAt, map_add, map_sum, map_smul, smul_eq_mul, shift, velocity,
    acceleration, slopes, curvatures, normals]
  change angle q p k + (∑ j, x.1 j * angle (u j) p k) +
      (1/2:ℝ)*(∑ j, ∑ l, (x.1 j*x.1 l)*angle (h j l) p k) +
      (∑ j, x.2 j * angle (d j) p k) = _
  simp only [mul_comm, mul_assoc, div_eq_mul_inv]
  ring

theorem row_is_normalized (q : Phase) (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (x : Coordinates) (p : Fin 15) :
    gramRow (centerWeights q) (slopes u) (curvatures h) (normals d) x p =
      normalized (phaseAt q u h d x) p := by
  apply Finset.sum_congr rfl
  intro k _
  rw [angle_phaseAt]
  simp only [centerWeights, cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [mul_comm Complex.I]

/-- Any honest Hadamard phase in the quadratic normal chart is a zero of
the same 21-dimensional equation whose normal derivative is estimated. -/
theorem physical_zero (w : Matrix (Fin 21) (Fin 30) ℝ) (q : Phase) (u : Fin 4 → Phase)
    (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase) (x : Parameters × Normal)
    (hg : gram (phaseAt q u h d (coordinates x)) = (6 : ℂ) • (1 : CM)) :
    equation w (centerWeights q) (slopes u) (curvatures h) (normals d) x = 0 := by
  have hz (p : Fin 15) : normalized (phaseAt q u h d (coordinates x)) p = 0 := by
    rw [normalization, hg]
    simp [Matrix.smul_apply, different_rows]
  have r : raw w (centerWeights q) (slopes u) (curvatures h) (normals d) (coordinates x) = 0 := by
    funext i
    simp [raw, row_is_normalized, hz]
  simp only [equation, r, map_zero]

#print axioms physical_zero
run_cmd do
  for n in [``angle_phaseAt,``row_is_normalized,``physical_zero] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedGram
