import json,re
from pathlib import Path
t=Path(__file__).resolve().parent;d=t/'pilot-signed-physical';allrows=json.loads((d/'original-sign-data.json').read_bytes());root=d/'MUB6Joint/SideSigns'
v=lambda xs:'!['+', '.join(map(str,xs))+']'
M=',\n    '.join(v(row) for row in allrows['modes9']);s='''import MUB6Joint.SideSigns.Box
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
  ![MODE_TABLE]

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
def center (s : Witness) (lower : Bool) (k : Fin 24) : ℚ :=
  ∑ h, weight lower k h * s.phases (rowIdx lower h) (colIdx lower h)

/-- Four tangent coordinates shared by all modes and nine entrywise normal perturbations. -/
def slope (s : Witness) (lower : Bool) (k : Fin 24) (j : Fin 13) : ℚ :=
  if hj : j.val < 4 then
    ∑ h, weight lower k h * ((s.frame.u (rowIdx lower h) (colIdx lower h) ⟨j.val,hj⟩ : ℚ) / s.frame.den)
  else weight lower k ⟨j.val-4, by omega⟩

def radius (s : Witness) (j : Fin 13) : ℚ := if j.val < 4 then s.radius else s.normal

def width (s : Witness) (lower : Bool) (k : Fin 24) : ℚ :=
  ∑ j, |slope s lower k j| * radius s j

def eps : ℚ := 1/65536

/-- Exact lower bound after combining the twenty-four linear derivatives in each physical coordinate. -/
def margin (s : Witness) (lower : Bool) (sine cosine : Fin 24 → ℚ) : ℚ :=
  (∑ k, sine k) -
    (∑ j, |∑ k, cosine k*slope s lower k j|*radius s j) -
    (∑ k, (width s lower k)^2 + eps*(1+width s lower k))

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
'''
# Both physical and trig witnesses occur in this module; use their canonical names.
s=s.replace('(s : Witness)','(s : QatlibOpenQuestions.MUB6.FourierSeedReuse.Witness)')
(root/'Bounds.lean').write_text(s.replace('MODE_TABLE',M))
for tag,row in allrows['charts'].items():
 n=int(re.search(r'\d+',tag)[0]);lo='true' if tag.endswith('Lower') else 'false';modes=row['integer_dot_keys']
 path=root/tag
 data=['import MUB6Joint.SideSigns.Bounds','import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00','','set_option autoImplicit false',f'namespace MUB6Joint.SideSigns.{tag}','open QatlibOpenQuestions.MUB6.FourierSeedReuse','','def sn : Fin 24 → ℚ := '+v(vv['S'] for vv in modes),'def cs : Fin 24 → ℚ := '+v(vv['C'] for vv in modes),f'end MUB6Joint.SideSigns.{tag}','']
 (path/'Data.lean').write_text('\n'.join(data))
 for h in range(0,24,4):
  ext=[f'import MUB6Joint.SideSigns.{tag}.Data',*[f'import MUB6Joint.SideSigns.{tag}.Trig{k:02}' for k in range(h,h+4)],'','set_option autoImplicit false','set_option maxRecDepth 32000','set_option maxHeartbeats 0',f'namespace MUB6Joint.SideSigns.{tag}','open QatlibOpenQuestions.MUB6.FourierSeedReuse QatlibOpenQuestions.MUB6.SeedAtlas.Trig','']
  for i in range(h,h+4):
   ext +=[f'theorem round{i:02} : rounded trace{i:02} (center Group00.seed{n} {lo} {i}) (sn {i}) (cs {i}) := by decide +kernel']
  ext += [f'end MUB6Joint.SideSigns.{tag}',''];(path/f'Bind{h:02}.lean').write_text('\n'.join(ext))
 scope='MUB6Joint.SideSigns.'+tag
 lines=[*(f'import {scope}.Bind{h:02}' for h in range(0,24,4)),'import Mathlib.Tactic.FinCases','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','set_option maxHeartbeats 0','set_option maxRecDepth 32000',f'namespace {scope}','open QatlibOpenQuestions.MUB6.FourierSeedReuse QatlibOpenQuestions.MUB6.SeedAtlas.Trig','',
    'def traces : Fin 24 → Checked := '+v(f'⟨trace{i:02}, trace{i:02}_checked⟩' for i in range(24)),'',
    f'private theorem binding (k : Fin 24) : rounded (traces k).val (center Group00.seed{n} {lo} k) (sn k) (cs k) := by','  fin_cases k',*('  · exact round'+f'{i:02}' for i in range(24)),'',
    f'private theorem widths : ∀ k, width Group00.seed{n} {lo} k ≤ 1 := by decide +kernel',
    f'private theorem positive : 1/20 < margin Group00.seed{n} {lo} sn cs := by decide +kernel','',
    '/-- An actual enclosed Fourier tube has the specified sign throughout this side block. -/',
    f'theorem bound (x : Fin 13 → ℝ) (hx : ∀ j, |x j| ≤ (radius Group00.seed{n} j : ℝ)) :',
    f'    (1:ℝ)/20 < ∑ k, Real.sin ((center Group00.seed{n} {lo} k : ℝ) + ∑ j, (slope Group00.seed{n} {lo} k j : ℝ)*x j) :=',
    f'  sign_bound _ _ sn cs traces binding widths positive x hx','','#print axioms bound','run_cmd do',
    '  for ax in ← Lean.collectAxioms '+chr(96)*2+'bound do','    unless #['+', '.join(chr(96)*2+a for a in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','      throwError "unexpected axiom {ax}"',f'end {scope}','']
 (path/'Result.lean').write_text('\n'.join(lines))
