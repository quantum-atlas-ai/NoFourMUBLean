module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified dyadic sine and cosine from finite double-angle traces
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Trig

structure Point where
  c : ℤ
  s : ℤ
deriving DecidableEq

def Point.C (a : Point) (d : ℤ) : ℚ := (a.c : ℚ) / d
def Point.S (a : Point) (d : ℤ) : ℚ := (a.s : ℚ) / d

/-- The additive reserve absorbs fixed-denominator rounding at the next doubling. -/
def Near (d : ℤ) (a : Point) (x e : ℝ) : Prop :=
  |Real.cos x - (a.C d : ℝ)| + 2 / (d : ℝ) ≤ e ∧
  |Real.sin x - (a.S d : ℝ)| + 2 / (d : ℝ) ≤ e

def initial (d : ℤ) (a : Point) (x e : ℚ) : Bool := decide
  (|x| ≤ 1 ∧ |x|^4*(5/96) + |(1-x^2/2)-a.C d| + (2 : ℚ)/(d : ℚ) ≤ e ∧
    |x|^5/100 + |(x-x^3/6)-a.S d| + (2 : ℚ)/(d : ℚ) ≤ e)

theorem initial_sound {d : ℤ} {a : Point} {x e : ℚ} (h : initial d a x e = true) :
    Near d a x e := by
  simp only [initial, decide_eq_true_eq] at h
  obtain ⟨h1,hc,hs⟩ := h
  have hx : |(x : ℝ)| ≤ 1 := by exact_mod_cast h1
  have cc : |(x:ℝ)|^4*(5/96)+|(1-(x:ℝ)^2/2)-(a.C d:ℝ)|+2/(d:ℝ) ≤ e := by
    have casted := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at casted
    exact casted
  have ss : |(x:ℝ)|^5/100+|((x:ℝ)-(x:ℝ)^3/6)-(a.S d:ℝ)|+2/(d:ℝ) ≤ e := by
    have casted := (Rat.cast_le (K := ℝ)).mpr hs
    push_cast at casted
    exact casted
  constructor
  · linarith only [Real.cos_bound hx, cc,
      abs_sub_le (Real.cos (x:ℝ)) (1-(x:ℝ)^2/2) (a.C d:ℝ)]
  · linarith only [Real.sin_bound hx, ss,
      abs_sub_le (Real.sin (x:ℝ)) ((x:ℝ)-(x:ℝ)^3/6) (a.S d:ℝ)]

def step (d : ℤ) (a b : Point) : Bool := decide
  (|a.c| ≤ d ∧ |a.s| ≤ d ∧
   |a.c*a.c - a.s*a.s - d*b.c| ≤ 6*d ∧ |2*a.s*a.c - d*b.s| ≤ 6*d)

private theorem product_error {x y a b e : ℝ} (hx : |x| ≤ 1) (hb : |b| ≤ 1)
    (hxa : |x-a| ≤ e) (hyb : |y-b| ≤ e) : |x*y-a*b| ≤ 2*e := by
  calc |x*y-a*b| = |x*(y-b)+(x-a)*b| := by congr 1; ring
       _ ≤ |x| * |y-b| + |x-a| * |b| := by simpa [abs_mul] using abs_add_le (x*(y-b)) ((x-a)*b)
       _ ≤ 1*e + e*1 := add_le_add (mul_le_mul hx hyb (abs_nonneg _) (by norm_num))
         (mul_le_mul hxa hb (abs_nonneg _) (le_trans (abs_nonneg _) hxa))
       _ = _ := by ring

private theorem scale_eq (a : Point) (d : ℤ) :
    (a.C d : ℝ) = (a.c : ℝ) / d ∧ (a.S d : ℝ) = (a.s : ℝ) / d := by
  simp [Point.C, Point.S]

theorem step_sound {d : ℤ} (hd : 0<d) {a b : Point} (h : step d a b = true)
    {x e : ℝ} (hx : Near d a x e) : Near d b (2*x) (4*e) := by
  simp only [step, decide_eq_true_eq] at h
  obtain ⟨ac,as_,hc,hs⟩ := h
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have ca : |(a.C d:ℝ)|≤1 := by
    rw [(scale_eq a d).1, abs_div, abs_of_pos dp]
    exact (div_le_one dp).2 (by exact_mod_cast ac)
  have sa : |(a.S d:ℝ)|≤1 := by
    rw [(scale_eq a d).2, abs_div, abs_of_pos dp]
    exact (div_le_one dp).2 (by exact_mod_cast as_)
  have ec : |(a.C d:ℝ)*(a.C d)-(a.S d:ℝ)*(a.S d)-(b.C d:ℝ)| ≤ 6/d := by
    rw [(scale_eq a d).1, (scale_eq a d).2, (scale_eq b d).1]
    have en : |(a.c:ℝ)*a.c-(a.s:ℝ)*a.s-(d:ℝ)*b.c| ≤ 6*(d:ℝ) := by exact_mod_cast hc
    have eq : (a.c:ℝ)/d*(a.c/d)-(a.s:ℝ)/d*(a.s/d)-(b.c:ℝ)/d =
        ((a.c:ℝ)*a.c-(a.s:ℝ)*a.s-(d:ℝ)*b.c)/((d:ℝ)*d) := by field_simp
    rw [eq,abs_div,abs_of_pos (mul_pos dp dp),div_le_div_iff₀ (mul_pos dp dp) dp]
    nlinarith only [mul_le_mul_of_nonneg_right en dp.le]
  have es : |2*(a.S d:ℝ)*(a.C d)-(b.S d:ℝ)|≤6/d := by
    rw [(scale_eq a d).1, (scale_eq a d).2, (scale_eq b d).2]
    have en : |2*(a.s:ℝ)*a.c-(d:ℝ)*b.s| ≤ 6*(d:ℝ) := by exact_mod_cast hs
    have eq : 2*((a.s:ℝ)/d)*(a.c/d)-(b.s:ℝ)/d =
        (2*(a.s:ℝ)*a.c-(d:ℝ)*b.s)/((d:ℝ)*d) := by field_simp
    rw [eq,abs_div,abs_of_pos (mul_pos dp dp),div_le_div_iff₀ (mul_pos dp dp) dp]
    nlinarith only [mul_le_mul_of_nonneg_right en dp.le]
  obtain ⟨xc,xs⟩ := hx
  have xc' : |Real.cos x - (a.C d:ℝ)| ≤ e-2/d := by linarith
  have xs' : |Real.sin x - (a.S d:ℝ)| ≤ e-2/d := by linarith
  have pc := product_error (Real.abs_cos_le_one x) ca xc' xc'
  have ps := product_error (Real.abs_sin_le_one x) sa xs' xs'
  have psc := product_error (Real.abs_sin_le_one x) ca xs' xc'
  have fraction : (6:ℝ)/d = 3*(2/(d:ℝ)) := by ring
  rw [fraction] at ec es
  constructor
  · rw [Real.cos_two_mul',sq,sq]
    have hdiff := abs_sub ((Real.cos x)*(Real.cos x)-(a.C d:ℝ)*(a.C d))
      ((Real.sin x)*(Real.sin x)-(a.S d:ℝ)*(a.S d))
    have ht := abs_sub_le ((Real.cos x)*(Real.cos x)-(Real.sin x)*(Real.sin x))
      ((a.C d:ℝ)*(a.C d)-(a.S d:ℝ)*(a.S d)) (b.C d:ℝ)
    have heq : Real.cos x*Real.cos x-Real.sin x*Real.sin x-((a.C d:ℝ)*(a.C d)-(a.S d:ℝ)*(a.S d))
        = (Real.cos x*Real.cos x-(a.C d:ℝ)*(a.C d))-(Real.sin x*Real.sin x-(a.S d:ℝ)*(a.S d)) := by ring
    rw [heq] at ht
    linarith only [ht,hdiff,pc,ps,ec]
  · rw [Real.sin_two_mul]
    have ht := abs_sub_le (2*Real.sin x*Real.cos x) (2*(a.S d:ℝ)*(a.C d)) (b.S d:ℝ)
    have heq : 2*Real.sin x*Real.cos x-2*(a.S d:ℝ)*(a.C d) =
        2*(Real.sin x*Real.cos x-(a.S d:ℝ)*(a.C d)) := by ring
    rw [heq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith only [ht,psc,es]

/-- Round each exact integer numerator after applying a double-angle identity. -/
def next (d : ℤ) (a : Point) : Point :=
  ⟨(a.c*a.c-a.s*a.s+d/2)/d, (2*a.s*a.c+d/2)/d⟩

/-- Every intermediate multiplication and the resulting endpoint of a bounded window. -/
def computes (d : ℤ) : ℕ → Point → Point → Bool
  | 0, a, b => decide (a=b)
  | n+1, a, b => step d a (next d a) && computes d n (next d a) b

theorem computes_sound {d : ℤ} (hd : 0<d) {n : ℕ} {a b : Point}
    (h : computes d n a b = true) (x e : ℝ) (hx : Near d a x e) :
    Near d b (2^n*x) (4^n*e) := by
  induction n generalizing a x e with
  | zero =>
    obtain rfl : a=b := by simpa [computes] using h
    simpa using hx
  | succ n ih =>
    simp only [computes,Bool.and_eq_true] at h
    have hh := ih h.2 (2*x) (4*e) (step_sound hd h.1 hx)
    simpa [pow_succ,mul_assoc] using hh

/-- Compose fixed-length windows from their independently reconstructed dyadic endpoints. -/
def windows (d : ℤ) (block : ℕ) : Point → List Point → Bool
  | _, [] => true
  | a, b :: tail => computes d block a b && windows d block b tail

def finish : Point → List Point → Point
  | a, [] => a
  | _, b :: tail => finish b tail

theorem windows_sound {d : ℤ} (hd : 0<d) (block : ℕ) (a : Point) (l : List Point)
    (h : windows d block a l = true) (x e : ℝ) (hx : Near d a x e) :
    Near d (finish a l) (2^(block*l.length)*x) (4^(block*l.length)*e) := by
  induction l generalizing a x e with
  | nil => simpa [finish] using hx
  | cons b tail ih =>
    simp only [windows,Bool.and_eq_true] at h
    have hh := ih b h.2 (2^block*x) (4^block*e) (computes_sound hd h.1 x e hx)
    simpa [finish,Nat.mul_succ,pow_add,mul_assoc] using hh


/-- All rows use the same fixed point scale and angle-halving depth. -/
def D : ℤ := 2^550
def error : ℚ := 1 / 2^241

structure Witness where
  angle : ℚ
  first : Point
  checkpoints : List Point
  endpoint : Point

def Witness.check (w : Witness) : Bool :=
  initial D w.first (w.angle / 2^128) (1 / 2^497) &&
  windows D 8 w.first w.checkpoints &&
  decide (w.checkpoints.length = 16 ∧ finish w.first w.checkpoints = w.endpoint)

/-- Unconditional analytic enclosure of sine and cosine of the original rational angle. -/
theorem Witness.sound (w : Witness) (hc : w.check = true) :
    |Real.cos (w.angle : ℝ) - (w.endpoint.C D : ℝ)| ≤ (error : ℝ) ∧
    |Real.sin (w.angle : ℝ) - (w.endpoint.S D : ℝ)| ≤ (error : ℝ) := by
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hi,hw⟩,hl,he⟩ := hc
  have h := windows_sound (d:=D) (by unfold D; positivity) 8 w.first w.checkpoints hw _ _ (initial_sound hi)
  rw [hl,he] at h
  have xeq : 2 ^ (8*16) * ((w.angle / 2^128 : ℚ):ℝ) = w.angle := by push_cast; ring
  have eeq : (4:ℝ) ^ (8*16) * ((1/2^497 : ℚ):ℝ) = (error : ℝ) := by
    have qeq : (4:ℚ) ^ (8*16) * (1/2^497) = error := by decide +kernel
    have hh := congrArg (fun q : ℚ => (q : ℝ)) qeq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hh
  rw [xeq,eeq] at h
  obtain ⟨c,s⟩ := h
  have hpos : 0 ≤ (2:ℝ)/(D:ℝ) := by unfold D; positivity
  exact ⟨by linarith,by linarith⟩

abbrev Checked := { w : Witness // w.check = true }

end QatlibOpenQuestions.MUB6.SeedAtlas.Trig
