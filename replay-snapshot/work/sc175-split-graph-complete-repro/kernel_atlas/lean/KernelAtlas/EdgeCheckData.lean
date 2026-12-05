import KernelAtlas.Labels
import KernelAtlas.Tables

/-! The original integer direct edge predicates and the default label. -/

namespace NoFourMUBs.KernelAtlas

/-- `(a − b) mod 192` for `a, b < 192`. -/
def dIdx (a b : ℕ) : ℕ := (a + 192 - b) % 192

def gadd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)

def zsum (tb : Tab) (A B : Lab) : ℤ × ℤ :=
  gadd (gadd (gadd (gadd (gadd (tb.eu 0) (tb.eu (dIdx A.w1 B.w1))) (tb.eu (dIdx A.w2 B.w2)))
    (tb.eu (dIdx A.w3 B.w3))) (tb.eu (dIdx A.w4 B.w4))) (tb.eu (dIdx A.w5 B.w5))

def znorm2 (z : ℤ × ℤ) : ℤ := z.1 * z.1 + z.2 * z.2

/-- `c = 2 π̄ s̄₆ (s_A + s_B) + 6 ε_U`. -/
def edgeC (tb : Tab) (pq : ParQ) (A B : Lab) : ℚ :=
  2 * pq.pihi * pq.s6hi * (((A.sn : ℚ) + B.sn) / 2 ^ 30) + 6 * tb.epsU

/-- The direct O test excludes the edge. -/
def edgeOB (tb : Tab) (pq : ParQ) (A B : Lab) : Bool :=
  decide ((edgeC tb pq A B * 2 ^ tb.p) ^ 2 < (znorm2 (zsum tb A B) : ℚ))

/-- The direct U test excludes the edge. -/
def edgeUB (tb : Tab) (pq : ParQ) (A B : Lab) : Bool :=
  decide (((pq.s6hi + edgeC tb pq A B) * 2 ^ tb.p) ^ 2 < (znorm2 (zsum tb A B) : ℚ)) ||
    decide (0 < pq.s6lo - edgeC tb pq A B ∧
      (znorm2 (zsum tb A B) : ℚ) < ((pq.s6lo - edgeC tb pq A B) * 2 ^ tb.p) ^ 2)

def labD : Lab := ⟨0, 0, 0, 0, 0, 0⟩

end NoFourMUBs.KernelAtlas
