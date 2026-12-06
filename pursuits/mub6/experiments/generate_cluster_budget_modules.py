"""Generate per-seed cluster-budget Lean modules from the captured packets.

For each seed with a base direct packet and a projected packet, run the
exact-rational grid search (solve_direct) at the given cluster constants
(t3, t4) and emit a self-contained Lean module

    QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasClusterBudgetNNNN

carrying the per-seed published scalars plus the cluster constants, with
`bounds_passes : bounds.passes = true := by decide +kernel` as the
cluster-membership scalar check.

Seeds whose arithmetic does not pass at the cluster constants are skipped
and reported (they belong to a different cluster; re-run with those
constants). Exact rational arithmetic only; the emitted module binds no
physical Jacobian or residual - those remain separate named obligations.

Example:
  generate_cluster_budget_modules.py <base_dir> <projected_dir> <out_dir> \
      --t3 171/50 --t4 473/100 --seeds 9,10
"""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path

from preflight_seed_c1_direct import solve_direct


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))


def frac_str(v):
    if v.denominator == 1:
        return str(v.numerator)
    return f"{v.numerator}/{v.denominator}"


TEMPLATE = """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
import Lean.Util.CollectAxioms

/-!
# Cluster-uniform scalar budget for seed {seed04d}
oq_supports: mub6

Per-seed data module of the projected C1 cluster route: the cubic/quartic
constants (t3, t4) are the grid-tau uniform cluster set ({t3}, {t4})
selected by the exact-rational screen; W, u, beta, l5, tau, r, budget,
gapP, gapU are per-seed published data (base + projected packets, seed
{seed}). `bounds_passes` is the cluster-membership scalar check. This
module does not bind the physical Jacobian or residual and does not
establish hC1 for any ball; those bindings remain separate named
obligations.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ClusterBudget.Seed{seed04d}

def W : ℚ := {W}
def r : ℚ := {r}
def budget : ℚ := {budget}
def tau : ℚ := {tau}
def u : ℚ := {u}
def x : ℚ := {x}
def beta : ℚ := {beta}
def l5 : ℚ := {l5}
def t3 : ℚ := {t3}
def t4 : ℚ := {t4}
def gapP : ℚ := {gapP}
def gapU : ℚ := {gapU}

def directRate : ℚ := (7/2)*W*x*(u*r+beta*r^2/2+x*tau)

def bounds : WholeBall.Bounds where
  r := r
  budget := budget
  tau := tau
  u := u
  x := x
  beta := beta
  c := directRate / r
  d := 0
  l3 := 0
  a2 := 0
  l3a := 0
  t3 := t3
  t4 := t4
  l5 := l5
  gapP := gapP
  gapU := gapU

theorem bounds_passes : bounds.passes = true := by decide +kernel
theorem bounds_rate : bounds.rate = directRate := by decide +kernel
theorem bounds_radius : bounds.r = r := rfl
theorem bounds_budget : bounds.budget = budget := rfl

#print axioms bounds_passes
run_cmd do
  for a in ← Lean.collectAxioms ``bounds_passes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do
      throwError "unexpected axiom {{a}}"

end QatlibOpenQuestions.MUB6.SeedAtlas.ClusterBudget.Seed{seed04d}
"""


def parse_frac(s):
    a, _, b = s.partition("/")
    return F(int(a), int(b) if b else 1)


def module_text(seed, t3, t4, base, proj):
    d = proj["direct"]
    W = F(base["lower"]["W"])
    out = solve_direct(F(d["r"]), F(d["budget"]), F(d["gapP"]), F(d["gapU"]),
                        W, F(d["u"]), F(d["beta"]), t3, t4, F(d["l5"]))
    if not out["passes"]:
        return None, out
    body = TEMPLATE.format(
        seed=seed, seed04d=f"{seed:04d}",
        W=frac_str(W), r=frac_str(F(d["r"])), budget=frac_str(F(d["budget"])),
        tau=frac_str(out["tau"]), u=frac_str(F(d["u"])),
        x=frac_str(F(10000000001, 10000000000)),
        beta=frac_str(F(d["beta"])), l5=frac_str(F(d["l5"])),
        t3=frac_str(t3), t4=frac_str(t4),
        gapP=frac_str(F(d["gapP"])), gapU=frac_str(F(d["gapU"])))
    return body, out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base_dir", type=Path)
    ap.add_argument("projected_dir", type=Path)
    ap.add_argument("out_dir", type=Path)
    ap.add_argument("--t3", required=True)
    ap.add_argument("--t4", required=True)
    ap.add_argument("--seeds", default="",
                    help="comma-separated seed indices; default: all with both packets")
    a = ap.parse_args()
    t3, t4 = parse_frac(a.t3), parse_frac(a.t4)
    a.out_dir.mkdir(parents=True, exist_ok=True)
    seeds = [int(s) for s in a.seeds.split(",") if s] if a.seeds else None
    rows = []
    for p in sorted(a.projected_dir.glob("Seed*ProjectedPacket.json.gz")):
        seed = int(p.stem[4:8])
        if seeds is not None and seed not in seeds:
            continue
        base_p = a.base_dir / f"Seed{seed:04}DirectTightPacket.json.gz"
        if not base_p.exists():
            continue
        body, out = module_text(seed, t3, t4, load(base_p), load(p))
        row = {"seed": seed,
               "base_sha256": sha(base_p), "projected_sha256": sha(p),
               "cluster_t3": str(t3), "cluster_t4": str(t4)}
        if body is None:
            row["passes"] = False
            rows.append(row)
            print(f"seed {seed}: does NOT pass at cluster constants - skipped", flush=True)
            continue
        out_p = a.out_dir / f"SeedAtlasClusterBudget{seed:04d}.lean"
        out_p.write_text(body)
        row["passes"] = True
        row["module"] = out_p.name
        row["source_sha256"] = sha(out_p)
        row["tau_witness"] = frac_str(out["tau"])
        rows.append(row)
        print(f"seed {seed}: emitted {out_p.name}", flush=True)
    manifest = {"cluster_t3": str(t3), "cluster_t4": str(t4),
                "generated": len([r for r in rows if r["passes"]]),
                "skipped": [r["seed"] for r in rows if not r["passes"] and "passes" in r],
                "rows": rows}
    (a.out_dir / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")


if __name__ == "__main__":
    main()
