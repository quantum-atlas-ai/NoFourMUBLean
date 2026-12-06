import KernelAtlas.X.SC175.UpperPairs.CachedJoint
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.ScaledJoint

/-- Integer coefficients, ordered as NJ, merged Y1, Gb, the six
    min coefficients, and two extra label-specific jRhs coefficients. -/
abbrev BallCoeffs := Fin 11 → ℤ

def ballRat (pq : ParQ) (tq : TParQ) (Z eW s : ℚ) (i : Fin 11) : ℚ :=
  match i.val with
  | 0 => 4*pq.pihi*tq.nbar
  | 1 => 4*pq.s6hi*pq.pihi*tq.nbar*eW*Z^2 + 4*pq.pihi^2*s^2*Z^2*eW
  | 2 => 4*pq.pihi^2*s^2
  | 3 => 24*pq.pihi^2*Z^2*(pq.Kbar*s+pq.rFbar)^2
  | 4 => 24*pq.pihi^2*Z^2*(pq.Kbar*s+pq.rbar)^2
  | 5 => 8*pq.pihi^2*Z*s*pq.rFbar
  | 6 => 8*pq.pihi^2*Z*s*pq.rbar
  | 7 => 4*pq.pihi^2*Z*pq.rFbar^2
  | 8 => 4*pq.pihi^2*Z*pq.rbar^2
  | 9 => 4*pq.pihi*s
  | _ => 4*pq.s6hi*pq.pihi*s*Z^2*eW

def BallValid (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW s : ℚ) (k : BallCoeffs) : Prop :=
  ∀ i, (k i:ℚ)=(D:ℚ)*ballRat pq tq Z eW s i

instance (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW s : ℚ) (k : BallCoeffs) :
    Decidable (BallValid D pq tq Z eW s k) := by
  unfold BallValid
  infer_instance

def ebInt (k : BallCoeffs) (NJ Gb Y1 Yinf SY2 SY1 SYinf : ℕ) : ℤ :=
  k 0*NJ+k 1*Y1+k 2*Gb+
    min (k 3*Yinf) (k 4*Y1)+
    min (k 5*SY2) (k 6*SY1)+
    min (k 7*SYinf) (k 8*SY1)

private theorem cast_min_int (a b : ℤ) : ((min a b:ℤ):ℚ)=min (a:ℚ) (b:ℚ) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (Rat.intCast_le_intCast.mpr h)]
  · rw [min_eq_right h,min_eq_right (Rat.intCast_le_intCast.mpr h)]

private theorem min_scale (d a b : ℚ) (hd : 0≤d) :
    min (d*a) (d*b)=d*min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hd)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hd)]

private theorem min_coeff (d c a b x y : ℚ) (h : 0≤d*c) :
    min ((d*(c*a))*x) ((d*(c*b))*y) = d*c*min (x*a) (y*b) := by
  calc
    _ = min (d*c*(x*a)) (d*c*(y*b)) := by congr 1 <;> ring
    _ = _ := min_scale (d*c) _ _ h

/-- All three original min branches are transported without an approximation.
    Only the finitely checked coefficients may be shared between edges. -/
theorem ebInt_eq (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW s : ℚ)
    (k : BallCoeffs) (h : BallValid D pq tq Z eW s k)
    (hD : 0≤(D:ℚ)) (hZ : 0≤Z) (hs : 0≤s)
    (NJ Gb Y1 Yinf SY2 SY1 SYinf : ℕ) :
    (ebInt k NJ Gb Y1 Yinf SY2 SY1 SYinf:ℚ)=
      (D:ℚ)*EBqQ pq tq Z eW s NJ Gb Y1 Yinf SY2 SY1 SYinf := by
  have h1 : 0≤(D:ℚ)*(24*pq.pihi^2*Z^2) :=
    mul_nonneg hD (mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) (sq_nonneg _))
  have h2 : 0≤(D:ℚ)*(8*pq.pihi^2*Z*s) :=
    mul_nonneg hD (mul_nonneg (mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) hZ) hs)
  have h3 : 0≤(D:ℚ)*(4*pq.pihi^2*Z) :=
    mul_nonneg hD (mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) hZ)
  unfold BallValid at h
  simp only [ebInt,Int.cast_add,Int.cast_mul,Int.cast_natCast,cast_min_int,h]
  change (D:ℚ)*ballRat pq tq Z eW s 0 * (NJ:ℚ)+
    (D:ℚ)*ballRat pq tq Z eW s 1 * (Y1:ℚ)+
    (D:ℚ)*ballRat pq tq Z eW s 2 * (Gb:ℚ)+
    min ((D:ℚ)*ballRat pq tq Z eW s 3*(Yinf:ℚ)) ((D:ℚ)*ballRat pq tq Z eW s 4*(Y1:ℚ))+
    min ((D:ℚ)*ballRat pq tq Z eW s 5*(SY2:ℚ)) ((D:ℚ)*ballRat pq tq Z eW s 6*(SY1:ℚ))+
    min ((D:ℚ)*ballRat pq tq Z eW s 7*(SYinf:ℚ)) ((D:ℚ)*ballRat pq tq Z eW s 8*(SY1:ℚ)) = _
  change (D:ℚ)*(4*pq.pihi*tq.nbar)*(NJ:ℚ) +
    (D:ℚ)*(4*pq.s6hi*pq.pihi*tq.nbar*eW*Z^2 + 4*pq.pihi^2*s^2*Z^2*eW)*(Y1:ℚ) +
    (D:ℚ)*(4*pq.pihi^2*s^2)*(Gb:ℚ) +
    min ((D:ℚ)*(24*pq.pihi^2*Z^2*(pq.Kbar*s+pq.rFbar)^2)*(Yinf:ℚ))
      ((D:ℚ)*(24*pq.pihi^2*Z^2*(pq.Kbar*s+pq.rbar)^2)*(Y1:ℚ)) +
    min ((D:ℚ)*(8*pq.pihi^2*Z*s*pq.rFbar)*(SY2:ℚ)) ((D:ℚ)*(8*pq.pihi^2*Z*s*pq.rbar)*(SY1:ℚ)) +
    min ((D:ℚ)*(4*pq.pihi^2*Z*pq.rFbar^2)*(SYinf:ℚ)) ((D:ℚ)*(4*pq.pihi^2*Z*pq.rbar^2)*(SY1:ℚ)) = _
  rw [min_coeff (D:ℚ) (24*pq.pihi^2*Z^2) _ _ _ _ h1,
    min_coeff (D:ℚ) (8*pq.pihi^2*Z*s) _ _ _ _ h2,
    min_coeff (D:ℚ) (4*pq.pihi^2*Z) _ _ _ _ h3]
  unfold EBqQ
  ring

#print axioms ebInt_eq
run_cmd do
  for n in [``cast_min_int,``min_coeff,``ebInt_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.ScaledJoint
