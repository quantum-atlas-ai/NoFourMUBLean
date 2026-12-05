import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransferShards
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.AffineCaps

open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer QatlibOpenQuestions.MUB6.SeedAtlas

/-- The homogeneous transfer row and the sphere cover name the same oriented cap. -/
def NamesCap (a : ChartedEntry) (c : Cap) : Prop :=
  0 < c.den ∧
  (∀ i : Fin 4, a.normal i.castSucc = ![(c.a : ℚ), c.b, c.c, c.d] i) ∧
  -(a.normal 4) * c.den = c.num

/-- On a physical boundary hit, the released affine transfer lands strictly inside its target
and has exactly the source phase up to the published integer winding. -/
theorem physical_interior {a : ChartedEntry} (valid : a.Valid) {c : Cap} (named : NamesCap a c)
    {w : Fin 4 → ℝ} (sphere : Real.sqrt (∑ i, w i ^ 2) = (a.sourceChart.radius : ℝ))
    (hit : c.Hits (a.sourceChart.radius : ℝ) w) :
    ∃ u : Fin 4 → ℝ, Real.sqrt (∑ i, u i ^ 2) < (a.targetChart.radius : ℝ) ∧
      ∀ i, (a.targetChart.center i : ℝ) + (∑ j, (a.targetChart.frame i j : ℝ) * u j) =
        (a.sourceChart.center i : ℝ) + (∑ j, (a.sourceChart.frame i j : ℝ) * w j) +
          2 * Real.pi * (a.winding i : ℝ) := by
  let r : ℝ := a.sourceChart.radius
  have hr : 0 < r := (Rat.cast_pos (K := ℝ)).mpr valid.2.1
  have normsq : ∑ i, w i ^ 2 = r ^ 2 := by
    change ∑ i, w i ^ 2 = (a.sourceChart.radius : ℝ) ^ 2
    rw [← sphere, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have unit : ∑ i, (w i / r)^2 = 1 := by
    calc
      ∑ i, (w i / r)^2 = (∑ i, w i^2) / r^2 := by
        simp only [div_pow]
        exact (Finset.sum_div Finset.univ (fun i : Fin 4 => w i ^ 2) (r^2)).symm
      _ = 1 := by rw [normsq, div_self (pow_ne_zero 2 hr.ne')]
  obtain ⟨hd, coords, height⟩ := named
  have den : (0 : ℝ) < c.den := by exact_mod_cast hd
  have hheight : -(a.normal 4 : ℝ) * (c.den : ℝ) = (c.num : ℝ) := by exact_mod_cast height
  have hsum : (∑ i : Fin 4, (a.normal i.castSucc : ℝ) * w i) =
      c.a * w 0 + c.b * w 1 + c.c * w 2 + c.d * w 3 := by
    simp only [coords, Fin.sum_univ_four]
    simp
  have cap : -(a.normal 4 : ℝ) ≤ ∑ i : Fin 4, (a.normal i.castSucc : ℝ) * (w i / r) := by
    have quotient : (∑ i : Fin 4, (a.normal i.castSucc : ℝ) * (w i / r)) =
        (∑ i : Fin 4, (a.normal i.castSucc : ℝ) * w i) / r := by
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    rw [quotient, hsum, le_div_iff₀ hr]
    apply (mul_le_mul_iff_right₀ den).mp
    calc
      (c.den : ℝ) * (-(a.normal 4 : ℝ) * r) = (c.num : ℝ) * r := by rw [← hheight]; ring
      _ ≤ _ := hit
  obtain ⟨u, hu, phase⟩ := a.target_interior valid (fun i => w i / r) unit cap
  have undo (j : Fin 4) : (a.sourceChart.radius : ℝ) * (w j / r) = w j := by
    change r * (w j / r) = w j
    field_simp
  exact ⟨u, hu, fun i => by simpa only [undo] using phase i⟩

#print axioms physical_interior
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_interior do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps
