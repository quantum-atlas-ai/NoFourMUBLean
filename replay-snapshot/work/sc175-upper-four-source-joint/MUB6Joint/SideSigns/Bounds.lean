import MUB6Joint.SideSigns.Box
import MUB6Joint.SideSigns.Spectrum
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.SideSigns
open QatlibOpenQuestions.MUB6.FourierSeedReuse QatlibOpenQuestions.MUB6.SeedAtlas.Trig
open QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

/-- Raw block-coordinate coefficient vectors of the twenty-four signed sine modes. -/
def exponent : Fin 24 → Fin 9 → ℤ :=
  ![![0, -1, 1, 1, 1, -2, -1, 0, 1],
    ![0, 1, -1, -1, 1, 0, 1, -2, 1],
    ![0, 1, -1, 1, -2, 1, -1, 1, 0],
    ![0, -1, 1, -1, 0, 1, 1, 1, -2],
    ![-1, 2, -1, 2, -1, -1, -1, -1, 2],
    ![1, -2, 1, -1, 1, 0, 0, 1, -1],
    ![1, -2, 1, 0, 1, -1, -1, 1, 0],
    ![-1, 2, -1, -1, -1, 2, 2, -1, -1],
    ![1, -1, 0, -2, 1, 1, 1, 0, -1],
    ![-1, 1, 0, 1, -2, 1, 0, 1, -1],
    ![-1, 1, 0, 0, 1, -1, 1, -2, 1],
    ![1, -1, 0, 1, 0, -1, -2, 1, 1],
    ![1, 0, -1, -2, 1, 1, 1, -1, 0],
    ![-1, 0, 1, 1, 1, -2, 0, -1, 1],
    ![-1, 0, 1, 0, -1, 1, 1, 1, -2],
    ![1, 0, -1, 1, -1, 0, -2, 1, 1],
    ![-1, -1, 2, 2, -1, -1, -1, 2, -1],
    ![1, 1, -2, -1, 0, 1, 0, -1, 1],
    ![1, 1, -2, 0, -1, 1, -1, 0, 1],
    ![-1, -1, 2, -1, 2, -1, 2, -1, -1],
    ![2, -1, -1, -1, -1, 2, -1, 2, -1],
    ![-2, 1, 1, 1, 0, -1, 1, -1, 0],
    ![-2, 1, 1, 1, -1, 0, 1, 0, -1],
    ![2, -1, -1, -1, 2, -1, -1, -1, 2]]

/-- All the contributing characters are invariant under phase scaling of rows and columns,
and their bottom-right four entries are precisely the four Laurent exponents. -/
theorem balanced : ∀ k : Fin 24,
    (∀ i : Fin 3, exponent k ⟨3*i.val, by omega⟩ + exponent k ⟨3*i.val+1, by omega⟩ +
      exponent k ⟨3*i.val+2, by omega⟩ = 0) ∧
    (∀ j : Fin 3, exponent k ⟨j.val, by omega⟩ + exponent k ⟨j.val+3, by omega⟩ +
      exponent k ⟨j.val+6, by omega⟩ = 0) ∧
    (exponent k 4, exponent k 5, exponent k 7, exponent k 8) = modeKey k := by decide +kernel

def rowIdx (lower : Bool) (h : Fin 9) : Fin 6 :=
  ⟨h.val/3 + (if lower then 3 else 0), by cases lower <;> simp <;> omega⟩

def colIdx (lower : Bool) (h : Fin 9) : Fin 6 :=
  ⟨h.val%3 + (if lower then 0 else 3), by cases lower <;> simp <;> omega⟩

def weight (lower : Bool) (k : Fin 24) (h : Fin 9) : ℚ :=
  if lower then -(exponent k h : ℚ) else (exponent k h : ℚ)

/-- The actual published phase along one side-signature character. -/
def center (s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness) (lower : Bool) (k : Fin 24) : ℚ :=
  ∑ h, weight lower k h * s.phases (rowIdx lower h) (colIdx lower h)

/-- Four tangent coordinates shared by all modes and nine entrywise normal perturbations. -/
def slope (s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness) (lower : Bool) (k : Fin 24) (j : Fin 13) : ℚ :=
  if hj : j.val < 4 then
    ∑ h, weight lower k h * ((s.frame.u (rowIdx lower h) (colIdx lower h) ⟨j.val,hj⟩ : ℚ) / s.frame.den)
  else weight lower k ⟨j.val-4, by omega⟩

def radius (s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness) (j : Fin 13) : ℚ := if j.val < 4 then s.radius else s.normal

def width (s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness) (lower : Bool) (k : Fin 24) : ℚ :=
  ∑ j, |slope s lower k j| * radius s j

def eps : ℚ := 1/65536

/-- Exact lower bound after combining the twenty-four linear derivatives in each physical coordinate. -/
def margin (s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness) (lower : Bool) (sine cosine : Fin 24 → ℚ) : ℚ :=
  (∑ k, sine k) -
    (∑ j, |∑ k, cosine k*slope s lower k j| *radius s j) -
    (∑ k, ((width s lower k)^2 + eps*(1+width s lower k)))

/-- A trace is tied to the actual original angle as well as to both coarsely rounded values. -/
def rounded (t : QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Witness) (a s c : ℚ) : Prop :=
  t.angle = a ∧ |t.endpoint.S D - s| + error ≤ eps ∧ |t.endpoint.C D - c| + error ≤ eps
instance (t : QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Witness) (a s c : ℚ) :
    Decidable (rounded t a s c) := by unfold rounded; infer_instance

private theorem real_round {a b δ η : ℚ} {v : ℝ}
    (h : |v-(a : ℝ)| ≤ (δ : ℝ)) (adj : |a-b|+δ ≤ η) : |v-(b:ℝ)| ≤ (η:ℝ) := by
  have q := (Rat.cast_le (K := ℝ)).mpr adj
  push_cast at q
  exact (abs_sub_le v (a:ℝ) (b:ℝ)).trans (by linarith only [h,q])

/-- Checked center trigonometry and rational bounds give a strict inequality at every point of the real tube. -/
theorem sign_bound (s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness) (lower : Bool) (sn cs : Fin 24 → ℚ)
    (tr : Fin 24 → Checked) (ht : ∀ k, rounded (tr k).val (center s lower k) (sn k) (cs k))
    (small : ∀ k, width s lower k ≤ 1) (good : 1/20 < margin s lower sn cs)
    (x : Fin 13 → ℝ) (hx : ∀ j, |x j| ≤ (radius s j : ℝ)) :
    (1:ℝ)/20 < ∑ k, Real.sin ((center s lower k : ℝ) + ∑ j, (slope s lower k j : ℝ)*x j) := by
  have limits (k : Fin 24) :=
    (tr k).val.sound (tr k).property
  have sn_ok (k : Fin 24) : |Real.sin (center s lower k : ℝ)-(sn k:ℝ)| ≤ (eps:ℝ) := by
    rw [← (ht k).1]
    exact real_round (limits k).2 (ht k).2.1
  have cs_ok (k : Fin 24) : |Real.cos (center s lower k : ℝ)-(cs k:ℝ)| ≤ (eps:ℝ) := by
    rw [← (ht k).1]
    exact real_round (limits k).1 (ht k).2.2
  have bound := summed_lower (fun k => (center s lower k : ℝ)) _ _
    (fun k j => (slope s lower k j : ℝ)) x (fun j => (radius s j : ℝ))
    (fun k => (width s lower k : ℝ)) (eps:ℝ) sn_ok cs_ok hx
    (fun k => by simp [width]) (fun k => by exact_mod_cast small k)
  have cert := (Rat.cast_lt (K := ℝ)).mpr good
  unfold margin at cert
  push_cast at cert
  exact cert.trans_le bound

#print axioms sign_bound
end MUB6Joint.SideSigns
