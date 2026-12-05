"""Associate each finite cap family with its own sphere theorem, then specialize once at the common radius."""
from pathlib import Path
import json
t=Path(__file__).resolve().parent
q=t/'group00-geometry-qa/MUB6Joint/Mixed/Group00Caps.lean';s=q.read_text();front=s[:s.index('/-- The cap families')].replace('import Mathlib.Tactic.FinCases','import Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.NormNum')
rows=json.loads((t/'group00-source-caps/charts.json').read_bytes());names=[f'⟨{count}, Generated.{tag}.caps, Generated.{tag}.sphereCovered⟩' for _,count,tag,_ in rows]
body='''private structure Family where
  n : Nat
  caps : Fin n → Cap
  hasHit : ∀ {r : ℝ}, 0 < r → ∀ {w : Fin 4 → ℝ}, Real.sqrt (∑ k, w k ^ 2) = r →
    ∃ j, (caps j).Hits r w

private def families : Fin 4 → Family :=
  !['''+',\n    '.join(names)+''']

/-- The cap families follow the order of the four checked source enclosures. -/
def published (i : Fin 4) : (Σ m : Nat, Fin m → Cap) :=
  ⟨(families i).n, (families i).caps⟩

private theorem common_radius (i : Fin 4) :
    (Group00.records.get i).2.val.radius = (5764607523034235 : ℚ) / 288230376151711744 := by
  fin_cases i <;> rfl

/-- At the released radius every boundary direction lies in one of this seed's own published caps. -/
theorem covers (i : Fin 4) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ k, w k ^ 2) = ((Group00.records.get i).2.val.radius : ℝ)) :
    ∃ j, ((published i).2 j).Hits ((Group00.records.get i).2.val.radius : ℝ) w := by
  apply (families i).hasHit _ hw
  apply (Rat.cast_pos (K := ℝ)).mpr
  rw [common_radius]
  norm_num

'''
(t/'Group00Caps.linear.lean').write_text(front+body+s[s.index('#print axioms covers'):])
