import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameData
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRowPairs
import QatlibOpenQuestions.OpenQuestions.MUB6.TangentGramBounds

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentArithmetic
open QatlibOpenQuestions.MUB6.TangentGram (Frame)
open QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian (rows rowIndex isImag)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded xscale)

abbrev Grid (n : ℕ) := Fin 6 → Fin 6 → Fin n → ℤ
abbrev Inverse := Matrix (Fin 21) (Fin 30) ℤ

def absInt (x : ℤ) : ℤ := x.natAbs

def chartScale : ℤ := 2^80

def inverseScale : ℤ := 2^16

def correctedScale (u : Frame) : ℤ := 36 * chartScale * (u.den : ℤ)

def chartScaled (m : Matrix (Fin 4) (Fin 4) ℚ) (a k : Fin 4) : ℚ :=
  (chartScale : ℚ) * m a k

def corners : Fin 4 → Fin 6 × Fin 6 := ![(1,1),(1,2),(2,1),(2,2)]

def reading (x : Grid 4) (i j : Fin 6) (k : Fin 4) : ℤ :=
  x i j k - x i 0 k - x 0 j k + x 0 0 k

def padded (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ) (i j : Fin 6) (k : Fin 4) : ℤ :=
  chartScale * u.u i j k + ∑ a : Fin 4, if corners a = (i,j) then
    (u.den : ℤ) * (chartScaled m a k).num -
      chartScale * reading u.u i j k else 0

def horizontal (x : Grid 4) (i j : Fin 6) (k : Fin 4) : ℤ :=
  36 * x i j k - 6 * (∑ b : Fin 6, x i b k) - 6 * (∑ a : Fin 6, x a j k) +
    ∑ a : Fin 6, ∑ b : Fin 6, x a b k

def corrected (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ) : Grid 4 :=
  horizontal (padded u m)

def correctionColumn (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ) (k : Fin 4) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6, (corrected u m i j k - (36 * chartScale) * u.u i j k)^2

def productScale : ℤ := 2^88

def coefficient (h : Tables) (p : Fin 30) (k : Fin 6) : ℤ :=
  let (i,j) := rows (rowIndex p)
  let a := h.re i k
  let b := h.im i k
  let c := h.re j k
  let d := h.im j k
  if isImag p then a*c+b*d else a*d-b*c

def width (h : Tables) (p : Fin 30) (k : Fin 6) : ℤ :=
  let (i,j) := rows (rowIndex p)
  2^18 * (absInt (h.re i k) + absInt (h.im i k) +
    absInt (h.re j k) + absInt (h.im j k)) + 2^37

def rowDifference {n : ℕ} (x : Grid n) (p : Fin 30) (k : Fin 6) (j : Fin n) : ℤ :=
  let (a,b) := rows (rowIndex p)
  x a k j - x b k j

def mid {n : ℕ} (h : Tables) (x : Grid n) (p : Fin 30) (j : Fin n) : ℤ :=
  ∑ k : Fin 6, coefficient h p k * rowDifference x p k j

def radius {n : ℕ} (h : Tables) (x : Grid n) (p : Fin 30) (j : Fin n) : ℤ :=
  ∑ k : Fin 6, width h p k * absInt (rowDifference x p k j)

def residualColumn (h : Tables) (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ) (j : Fin 4) : ℤ :=
  ∑ p : Fin 30, (absInt (mid h (corrected u m) p j) + radius h (corrected u m) p j)^2

def inverseRow (b : Inverse) (i : Fin 21) : ℤ :=
  ∑ p : Fin 30, (b i p)^2

def defectScale : ℤ := productScale * xscale * inverseScale

def defect (h : Tables) (b : Inverse) (i j : Fin 21) : ℤ :=
  let center := ∑ p : Fin 30, b i p * mid h expanded p j
  let error := ∑ p : Fin 30, absInt (b i p) * radius h expanded p j
  absInt ((if i = j then defectScale else 0) - center) + error

def defectRow (h : Tables) (b : Inverse) (i : Fin 21) : ℤ :=
  ∑ j : Fin 21, (defect h b i j)^2

end MUB6Joint.PilotBox.TangentArithmetic
