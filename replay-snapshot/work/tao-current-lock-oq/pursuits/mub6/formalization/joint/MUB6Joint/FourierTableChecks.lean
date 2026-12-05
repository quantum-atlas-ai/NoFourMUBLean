import MUB6Joint.FourierPhaseGrid
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceFourierBound
import Lean.Util.CollectAxioms

/-! Exact rational input checks for the actual Fourier polynomial on a complete source ellipsoid. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
namespace MUB6Joint.FourierTableChecks
open QatlibOpenQuestions.MUB6.SeedAtlas
open Laurent FourierPhaseGrid SourceFourier StrictEndpoints FourierTaylor

/-- Multiply a rational phase by i, k times. -/
def rotate (z : Pair) : ℕ → Pair
  | 0 => z
  | k+1 => let v := rotate z k; (-v.2,v.1)

/-- A frequency component after applying the seed radius and the four-by-four frame. -/
def dir (B : Fin 4 → Fin 4 → ℚ) (k : Key) (j : Fin 4) : ℚ :=
  k.1*B 0 j+k.2.1*B 1 j+k.2.2.1*B 2 j+k.2.2.2*B 3 j

/-- The signed rational moment before division by k factorial. -/
def rawMoment (a : Index → Pair) (B : Fin 4 → Fin 4 → ℚ) (k : ℕ) (p : Fin k → Fin 4) : ℚ :=
  ∑ i, (coefficient i:ℚ)*(rotate (a i) k).1*(∏ j, dir B (frequency i) (p j))

/-- The dyadic bound of the recorded endpoint at each of the four orders. -/
def qWidth (s : Endpoint) (j : Fin 4) : ℚ :=
  ((![s.first,s.second,s.third,s.fourth] j : ℕ):ℚ)/2^40

/-- All physical bounds are inequalities on rational numbers computed from the same coordinates. -/
structure Checks (n : Fin 2775) (θ : Fin 4 → ℚ) (B : Fin 4 → Fin 4 → ℚ)
    (a : Index → Pair) (d : Index → ℚ) : Prop where
  angles : ∀ i, |θ i| ≤ 4
  phases : ∀ i, a i = rounded θ (frequency i)
  diam : ∀ i, ∑ j, (dir B (frequency i) j)^2 ≤ (d i)^2
  nonneg : ∀ i, 0 ≤ d i
  center : ∑ i, (coefficient i:ℚ)*(a i).1 = ((atSeed n).center:ℚ)/2^50
  moments : ∀ j : Fin 4, ∑ p, (rawMoment a B (j.val+1) p)^2 ≤
    (((j.val+1).factorial:ℚ)*qWidth (atSeed n) j)^2
  tail : ∑ i, |(coefficient i:ℚ)| *(d i)^5 ≤ ((atSeed n).tail:ℚ)/(2^40)^5

private theorem rotation (z : Pair) (k : ℕ) : value (rotate z k) = value z*Complex.I^k := by
  induction k with
  | zero => simp [rotate]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← ih]
    change ((-(rotate z k).2:ℚ):ℂ) + ((rotate z k).1:ℂ)*Complex.I =
      (((rotate z k).1:ℂ)+((rotate z k).2:ℂ)*Complex.I)*Complex.I
    push_cast
    linear_combination -((rotate z k).2:ℂ)*Complex.I_sq

private theorem real_value (z : Pair) : (value z).re = (z.1:ℝ) := by simp [value,Complex.mul_re]

private theorem dir_cast (B : Fin 4 → Fin 4 → ℚ) (k : Key) (j : Fin 4) :
    (dir B k j:ℝ) = direction (fun u v => (B u v:ℝ)) k j := by
  simp [dir,direction,arg]

private theorem moment_cast (a : Index → Pair) (B : Fin 4 → Fin 4 → ℚ) (k : ℕ) (p : Fin k → Fin 4) :
    (rawMoment a B k p:ℝ) = moment (fun i => (coefficient i:ℝ)) (fun i => value (a i))
      (fun i => direction (fun u v => (B u v:ℝ)) (frequency i)) k p := by
  simp only [rawMoment,moment,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Rat.cast_prod,dir_cast,
    ← rotation,real_value]

private theorem all_degrees : modes.all (fun t => decide (degree t.1 ≤ 16)) = true := by decide +kernel

/-- An exact rational replay of one row implies physical strictness throughout that ellipsoid. -/
theorem physical {n : Fin 2775} {θ : Fin 4 → ℚ} {B : Fin 4 → Fin 4 → ℚ}
    {a : Index → Pair} {d : Index → ℚ} (c : Checks n θ B a d)
    (w : Fin 4 → ℝ) (ball : ∑ j, (w j)^2 ≤ 1) :
    (1:ℝ)/2 < Affine.strictR (fun j => Complex.exp
      ((chart (fun u => (θ u:ℝ)) (fun u v => (B u v:ℝ)) w j:ℂ)*Complex.I)) := by
  apply SourceFourier.strict n _ _ (fun i => value (a i)) (fun i => (d i:ℝ))
  · intro i
    rw [c.phases]
    apply FourierPhaseGrid.error
    · intro j
      exact_mod_cast c.angles j
    · exact of_decide_eq_true (List.all_eq_true.mp all_degrees _ (List.get_mem modes i))
  · intro i
    simp_rw [← dir_cast]
    exact_mod_cast c.diam i
  · intro i
    exact_mod_cast c.nonneg i
  · simp only [real_value]
    exact_mod_cast c.center
  · intro j
    simp_rw [← moment_cast]
    have cast : (qWidth (atSeed n) j:ℝ) = width (atSeed n) j := by simp [qWidth,width]
    rw [← cast]
    exact_mod_cast c.moments j
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast,
      Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        ((Rat.cast_le (K := ℝ)).2 c.tail)
  · exact ball

#print axioms physical
run_cmd do
  for ax in ← Lean.collectAxioms ``physical do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierTableChecks
