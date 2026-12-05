module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFourierCoordinates
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFourierBound
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentTable
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStrictComparisons
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Original discriminant strictness on a complete ellipsoid from the finite Fourier input checks.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SourceFourier
open Laurent FourierTaylor StrictEndpoints

/-- The constant term followed by positive frequencies with their conjugate partners included. -/
def modes : Terms := constant Table.dc ++ Table.positive.map fun t => (t.1, 2*t.2)
abbrev Index := Fin modes.length
def frequency (i : Index) : Key := (modes.get i).1
def coefficient (i : Index) : ℤ := (modes.get i).2

private theorem list_mass (p : Terms) :
    (p.map (fun t => |t.2|)).sum = ∑ j : Fin p.length, |(p.get j).2| := by
  induction p with
  | nil => simp
  | cons t p ih =>
    change _ = ∑ j : Fin (p.length+1), |((t :: p).get j).2|
    rw [Fin.sum_univ_succ]
    change |t.2| + (p.map (fun a => |a.2|)).sum = |t.2| + ∑ j : Fin p.length, |(p.get j).2|
    rw [ih]

private theorem int_mass : (modes.map (fun t => |t.2|)).sum = (5038848:ℤ) := by decide +kernel

/-- Total absolute weight of the actual 1,042 real modes. -/
theorem weight : (∑ i : Index, |(coefficient i:ℝ)|) = 5038848 := by
  have h : (∑ i : Index, |coefficient i|) = 5038848 := (list_mass modes).symm.trans int_mass
  exact_mod_cast h

/-- The finite physical Fourier sum on any four radian angles. -/
theorem at_point (x : Fin 4 → ℝ) :
    Affine.strictR (fun j => Complex.exp ((x j:ℂ)*Complex.I)) =
      ∑ i : Index, (coefficient i:ℝ)*((radian x).atKey (frequency i)).re := by
  change _ = ∑ i : Fin modes.length, ((modes.get i).2:ℝ)*((radian x).atKey (modes.get i).1).re
  rw [← real_indexed,Table.real_modes]
  have app (p q : Terms) : eval (radian x) (p++q) = eval (radian x) p + eval (radian x) q := by simp [eval]
  rw [modes, app,constant_eval,eval_doubled,Complex.add_re]
  simp [Complex.mul_re]

/-- The four outward-rounded Frobenius bounds stored in the endpoint. -/
noncomputable def width (s : Endpoint) (j : Fin 4) : ℝ :=
  ((![s.first,s.second,s.third,s.fourth] j : ℕ):ℝ)/2^40

/-- The real inputs in this test have the original common dyadic scales. -/
noncomputable abbrev ε : ℝ := 1/2^29

/-- Match the per-mode errors, moment norms and tail sum to the verified endpoint, uniformly in w. -/
theorem strict (n : Fin 2775) (θ : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) (a : Index → ℂ) (d : Index → ℝ)
    (error : ∀ i, ‖(radian θ).atKey (frequency i) - a i‖ ≤ ε)
    (rad : ∀ i, ∑ j, (direction B (frequency i) j)^2 ≤ (d i)^2) (dpos : ∀ i, 0 ≤ d i)
    (center : (∑ i : Index, (coefficient i:ℝ)*(a i).re) = ((atSeed n).center:ℝ)/2^50)
    (mom : ∀ j : Fin 4, (∑ p, (moment (fun i => (coefficient i:ℝ)) a
      (fun i => direction B (frequency i)) (j.val+1) p)^2) ≤ ((j.val+1).factorial * width (atSeed n) j)^2)
    (tail : (∑ i : Index, |(coefficient i:ℝ)| *(d i)^5) ≤ ((atSeed n).tail:ℝ)/(2^40)^5)
    (w : Fin 4 → ℝ) (ball : ∑ j, (w j)^2 ≤ 1) :
    (1:ℝ)/2 < Affine.strictR (fun j => Complex.exp ((chart θ B w j : ℂ)*Complex.I)) := by
  let s := atSeed n
  have nonneg (j : Fin 4) : 0 ≤ width s j := by unfold width; positivity
  have l := whole_lower (fun i => (coefficient i:ℝ)) d (fun i => (radian θ).atKey (frequency i)) a
    (fun i => direction B (frequency i)) ε (width s) (fun i => radian_unit θ _) error rad dpos nonneg mom w ball
  have charges : (∑ i : Index, |(coefficient i:ℝ)| *(ε+(1+ε)*d i^5/120)) =
      5038848*ε + (1+ε)/120*(∑ i : Index, |(coefficient i:ℝ)| *d i^5) := by
    calc _ = ∑ i : Index, (|(coefficient i:ℝ)| *ε + ((1+ε)/120)*(|(coefficient i:ℝ)| *d i^5)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
         _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,weight]
  have widths : (∑ j, width s j) = ((s.first+s.second+s.third+s.fourth : Nat):ℝ)/2^40 := by
    simp only [Fin.sum_univ_four,width]
    push_cast
    norm_num
    ring
  have estimate_eq : ((estimate s : ℚ):ℝ) =
      (s.center:ℝ)/2^50 - (∑ j, width s j) - (5038848*ε+(1+ε)/120*((s.tail:ℝ)/(2^40)^5)) := by
    rw [widths]
    unfold estimate ε
    push_cast
    ring
  have rational_bound : (1:ℚ)/2 < estimate s := all_estimates n
  have certified : (1:ℝ)/2 < ((estimate s : ℚ):ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr rational_bound
  have penalty := mul_le_mul_of_nonneg_left tail (by norm_num [ε] : 0 ≤ (1+ε)/120)
  rw [estimate_eq] at certified
  rw [center,charges] at l
  rw [at_point]
  simp_rw [chart_factor]
  change (1:ℝ)/2 < ∑ i : Index, (coefficient i:ℝ)*((radian θ).atKey (frequency i)*
    Complex.exp (Complex.I*(dot (direction B (frequency i)) w:ℂ))).re
  dsimp only [s] at *
  linarith

#print axioms strict
run_cmd do
  for ax in ← Lean.collectAxioms ``strict do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SourceFourier
