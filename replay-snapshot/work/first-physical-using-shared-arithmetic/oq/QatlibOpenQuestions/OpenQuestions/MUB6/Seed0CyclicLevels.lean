module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCCyclicColumn
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRoundedCenter

/-! The certified cyclic integer test parameters at all four released seed-zero resolutions.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.Seed0CyclicLevels
open StageCCyclicColumn

/-- Source subdivision levels in their original order. -/
inductive Level where
  | coarse | second | third | terminal
  deriving DecidableEq

def Level.size : Level → ℕ
  | .coarse => 12 | .second => 24 | .third => 48 | .terminal => 96

/-- Numerator of a midpoint in units of one tick before multiplying by its odd digit. -/
def Level.stride : Level → ℤ
  | .coarse => 24 | .second => 12 | .third => 6 | .terminal => 3

/-- Band endpoints include discretization, table error and all closed-box perturbations. -/
def Level.band : Level → Band
  | .coarse => seed0Coarse
  | .second => ⟨160056123,329843877⟩
  | .third => ⟨192794218,297105782⟩
  | .terminal => ⟨209163266,280736734⟩

def Level.half (l : Level) : ℚ := 1 / (2 * (l.size : ℚ))

/-- The complete real midpoint has an exactly zero reference phase. -/
def Level.ticks (l : Level) (b : Fin 5 → Fin l.size) : Fin 6 → ℤ :=
  Fin.cases 0 fun i => l.stride * (2*(b i : ℤ)+1)

theorem tick_mid (l : Level) (b : Fin 5 → Fin l.size) (i : Fin 5) :
    ((l.ticks b i.succ : ℤ) : ℝ)/576 = (2*((b i).val : ℝ)+1) / (2*(l.size : ℝ)) := by
  cases l <;> simp only [Level.ticks, Fin.cases_succ, Level.stride, Level.size, Int.cast_mul,
    Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat] <;> ring

theorem valid (l : Level) : l.band.valid l.half SeedAtlas.FirstRecordFrame.gridCol = true := by
  cases l <;> decide +kernel

end QatlibOpenQuestions.MUB6.Seed0CyclicLevels
