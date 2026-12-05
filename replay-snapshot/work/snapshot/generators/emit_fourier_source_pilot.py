"""Materialize a source ellipsoid with exact finite checks, split by derivative order."""
from fractions import Fraction
from pathlib import Path
import argparse
from check_atlas_center_norms import rounded_phase
from check_atlas_strictness import BOUND_SCALE, CHAR_SCALE, character_table, check, setup, upper_root
from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic


def rat(x):
    x = Fraction(x)
    return f"({x.numerator}/{x.denominator})"


def vec(items):
    return "![" + ", ".join(items) + "]"


def write(target, name, imports, body):
    text = "\n".join(f"import {imp}" for imp in [*imports,"Lean.Util.CollectAxioms"])
    text += "\n\nset_option autoImplicit false\nset_option warningAsError true\n"
    text += "set_option maxRecDepth 80000\nset_option maxHeartbeats 0\n"
    text += f"namespace MUB6Joint.FourierPilot.{name}\n"
    text += body.strip() + f"\nend MUB6Joint.FourierPilot.{name}\n"
    target.mkdir(parents=True,exist_ok=True)
    (target/(name+".lean")).write_text(text)


def audit(theorem):
    return f"""#print axioms {theorem}
run_cmd do
  for ax in ← Lean.collectAxioms ``{theorem} do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""


def emit(target,i):
    seed = read_atlas()[i]
    θ = list(map(decode_dyadic,seed["theta0"]))
    M = list(map(decode_dyadic,seed["Mth"]))
    radius = decode_dyadic(seed["r"])
    modes,matrices,orders = setup()
    cs = character_table(θ,modes)
    B = [radius*x for x in M]
    den = max(x.denominator for x in B)
    frame = [[int(x*den) for x in B[j:j+4]] for j in range(0,16,4)]
    assert all(Fraction(frame[j//4][j%4],den)==x for j,x in enumerate(B))
    ds = [upper_root(sum(sum(n[h]*frame[h][j] for h in range(4))**2 for j in range(4)),den) for n,_ in modes]
    center,terms,tail,_ = check(seed,modes,matrices,orders)
    assert center==sum(c*z[0] for (_,c),z in zip(modes,cs))
    assert tail==sum(abs(c)*d**5 for (_,c),d in zip(modes,ds))
    # The Lean merge checker stores the nonconstant positive frequencies in their radix-nine order.
    def key(row):
        k = row[0]
        return (k != (0,0,0,0), k[0]+9*(k[1]+9*(k[2]+9*k[3])))
    permutation = sorted(range(len(modes)), key=lambda j:key(modes[j]))
    cs = [cs[j] for j in permutation]
    ds = [ds[j] for j in permutation]
    base = f"Seed{i:04}"
    table = "\n".join("  "+", ".join(f"({u},{v})" for u,v in cs[j:j+16])+("," if j+16<len(cs) else "") for j in range(0,len(cs),16))
    lengths = "\n".join("  "+", ".join(map(str,ds[j:j+24]))+("," if j+24<len(ds) else "") for j in range(0,len(ds),24))
    grid = [rounded_phase(x) for x in θ]
    write(target,base,["MUB6Joint.FourierPhaseGrid"],f"""
open MUB6Joint.FourierPhaseGrid NoFourMUBs.KernelAtlas

def angles : Fin 4 → ℚ := {vec(map(rat,θ))}
def radius : ℚ := {rat(radius)}
def frame : Fin 4 → Fin 4 → ℚ := {vec(vec(map(rat,M[j:j+4])) for j in range(0,16,4))}
def scaled (i j : Fin 4) : ℚ := radius * frame i j
def initial : Fin 4 → ℤ × ℤ := {vec(f'({u},{v})' for u,v in grid)}

/-- The fixed 34-bit base grid is computed by the original angular Taylor program. -/
theorem initial_ok (j : Fin 4) : cisRound (angles j) 26 34 = initial j := by
  fin_cases j <;> decide +kernel

def characters : Array (ℤ × ℤ) := #[
{table}]
def diameters : Array ℕ := #[
{lengths}]
theorem counts : characters.size = 1042 ∧ diameters.size = 1042 := by decide +kernel
{audit('initial_ok')}""")
    data = base+"Checks"
    write(target,data,[f"MUB6Joint.FourierPilot.{base}","MUB6Joint.FourierTableChecks"],f"""
open QatlibOpenQuestions.MUB6.SeedAtlas
open Laurent SourceFourier StrictEndpoints MUB6Joint.FourierPhaseGrid MUB6Joint.FourierTableChecks {base}
def amplitude (j : Index) : Pair := decode characters[j.val]! 50
def radial (j : Index) : ℚ := (diameters[j.val]!:ℚ)/2^40

theorem small (j : Fin 4) : |angles j| ≤ 4 := by fin_cases j <;> decide +kernel
theorem initial_character (j : Index) : amplitude j = rounded angles (frequency j) := by
  have h : ∀ i : Index, amplitude i = rounded angles (frequency i) := by decide +kernel
  exact h j
theorem radial_nonneg (j : Index) : 0 ≤ radial j := by unfold radial; positivity
theorem diam : ∀ i : Index, ∑ j, (dir scaled (frequency i) j)^2 ≤ (radial i)^2 := by decide +kernel
theorem center : (∑ i : Index, (coefficient i:ℚ)*(amplitude i).1) = ((atSeed {i}).center:ℚ)/2^50 := by decide +kernel
theorem tail_bound : ∑ i : Index, |(coefficient i:ℚ)|*(radial i)^5 ≤ ((atSeed {i}).tail:ℚ)/(2^40)^5 := by decide +kernel
{audit('initial_character')}
""")
    orderNames=[]
    for k in range(1,5):
        name=base+"Moment"+str(k)
        orderNames.append(name)
        write(target,name,[f"MUB6Joint.FourierPilot.{data}"],f"""
open QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints MUB6Joint.FourierTableChecks {base} {data}
theorem bound : (∑ p, (rawMoment amplitude scaled {k} p)^2) ≤
    ((({k}:ℕ).factorial:ℚ)*qWidth (atSeed {i}) {k-1})^2 := by decide +kernel
{audit('bound')}""")
    write(target,base+"Physical",[f"MUB6Joint.FourierPilot.{s}" for s in orderNames],f"""
open QatlibOpenQuestions.MUB6.SeedAtlas MUB6Joint.FourierTableChecks {base} {data}
theorem input : Checks {i} angles scaled amplitude radial where
  angles := small
  phases := initial_character
  nonneg := radial_nonneg
  diam := diam
  center := center
  tail := tail_bound
  moments j := by
    fin_cases j
{chr(10).join('    · exact '+name+'.bound' for name in orderNames)}

theorem strict (w : Fin 4 → ℝ) (hw : ∑ j, (w j)^2 ≤ 1) :
    (1:ℝ)/2 < Affine.strictR (fun j => Complex.exp ((Laurent.chart
      (fun u => (angles u:ℝ)) (fun u v => (scaled u v:ℝ)) w j:ℂ)*Complex.I)) :=
  physical input w hw
{audit('strict')}""")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--seed",type=int,default=2728,choices=range(2775),metavar="0..2774")
    opts=p.parse_args()
    emit(opts.directory,opts.seed)
