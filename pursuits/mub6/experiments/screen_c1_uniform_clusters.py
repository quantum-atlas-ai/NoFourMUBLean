"""Full-population exact-rational screen of uniform C1 constant clusters.

Reads the projected C1 packets (preflight_seed_c1_projected) and the base
direct packets (batch_seed_c1_direct), then re-runs the phase-budget
arithmetic (solve_direct) with candidate uniform constants:

  protocol fixed-tau: margins at each seed's packet-recorded tau
    (reproduces the 2026-12-06 seven-packet screen semantics)
  protocol grid-tau: the 128-point tau grid is re-optimized per candidate
    (the semantics of a generic theorem with a per-seed tau witness)

  regime A: one global (t3, t4, W) triple - the componentwise maxima
  regime B: one uniform (t3, t4) with per-seed W - the K=1 test
  regime C: hierarchical clusters of (t3, t4) with per-seed W, minimal K:
    top-down (global-max cluster first), then ascending greedy on failures

Cluster constants are >= every covered member's projected (t3, t4)
componentwise; each projected pair is an already-achievable upper bound
from a projected Gram certificate, so the max stays sound for every
member. Pass is monotone: larger (t3, t4) never rescues a failing seed.

Exact rational arithmetic only. This screen is not a Lean proof and no
ball is accepted by it; it selects constants for the generic-theorem route.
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


def inputs(proj, base):
    d = proj["direct"]
    return {"seed": proj["seed"],
            "W": F(base["lower"]["W"]),
            "r": F(d["r"]), "budget": F(d["budget"]),
            "gapP": F(d["gapP"]), "gapU": F(d["gapU"]),
            "u": F(d["u"]), "beta": F(d["beta"]), "l5": F(d["l5"]),
            "tau": F(d["tau"]) if "tau" in d else None,
            "proj_t3": F(d["t3"]), "proj_t4": F(d["t4"])}


def run_seed(s, t3, t4, W=None):
    return solve_direct(s["r"], s["budget"], s["gapP"], s["gapU"],
                        s["W"] if W is None else W, s["u"], s["beta"], t3, t4, s["l5"])


def margins_fixed_tau(s, t3, t4):
    x = F(1) + F(1, 10**10)
    tau = s["tau"]
    rate = s["W"]*F(7,2)*x*(s["u"]*s["r"]+s["beta"]*s["r"]*s["r"]/2+x*tau)
    residual = t3*s["r"]**3/6+t4*s["r"]**4/24+s["l5"]*s["r"]**5/120
    self_margin = tau-residual-rate*tau
    phase = s["budget"]-(s["beta"]*s["r"]*s["r"]/2+x*tau+s["gapP"]+s["r"]*s["gapU"])
    return {"rate": rate, "self_margin": self_margin, "phase_margin": phase,
            "passes": 0 <= rate < 1 and self_margin > 0 and phase > 0}


def cover(seeds, t3, t4):
    ok, bad = [], []
    for s in seeds:
        (ok if run_seed(s, t3, t4)["passes"] else bad).append(s)
    return ok, bad


def greedy_ascending(seeds):
    """Minimal clusters for seeds that the global maximum already failed.

    Ascending by projected t3: the running cluster constants are the
    componentwise max of members; every member is re-checked whenever the
    constants grow. Sound by construction (constants >= member proj)."""
    order = sorted(seeds, key=lambda s: (s["proj_t3"], s["proj_t4"]))
    clusters = []
    for s in order:
        placed = False
        for c in clusters:
            t3 = max(c["t3"], s["proj_t3"])
            t4 = max(c["t4"], s["proj_t4"])
            if all(run_seed(m, t3, t4)["passes"] for m in c["members"] + [s]):
                c["t3"], c["t4"], placed = t3, t4, True
                c["members"].append(s)
                break
        if not placed:
            clusters.append({"t3": s["proj_t3"], "t4": s["proj_t4"], "members": [s]})
    return clusters


def screen(seeds, receipt_path, reproduction):
    n = len(seeds)
    t3g = max(s["proj_t3"] for s in seeds)
    t4g = max(s["proj_t4"] for s in seeds)
    wg = max(s["W"] for s in seeds)

    # Regime A: global triple (max t3, max t4, max W).
    a_pass = sum(run_seed(s, t3g, t4g, W=wg)["passes"] for s in seeds)

    # Regime B: uniform (t3, t4) with per-seed W - the K=1 test.
    ok_global, bad_global = cover(seeds, t3g, t4g)

    # Regime C: global cluster + greedy on the failures.
    clusters = [{"t3": t3g, "t4": t4g, "members": ok_global}]
    if bad_global:
        clusters += greedy_ascending(bad_global)
    c_rows = []
    for c in clusters:
        if not c["members"]:
            continue
        worst_self = min(run_seed(m, c["t3"], c["t4"])["self_margin"] for m in c["members"])
        c_rows.append({"t3": str(c["t3"]), "t4": str(c["t4"]),
                       "members": [m["seed"] for m in c["members"]],
                       "size": len(c["members"]),
                       "worst_self_margin": str(worst_self)})
    covered = sum(r["size"] for r in c_rows)

    # Reproduction of the 2026-12-06 screen semantics (fixed tau, uniform
    # candidate (342/100, 473/100)) for continuity of the record.
    repro_rows = []
    if reproduction:
        t3c, t4c = F(342, 100), F(473, 100)
        for s in seeds:
            out = margins_fixed_tau(s, t3c, t4c)
            repro_rows.append({"seed": s["seed"], "passes": out["passes"],
                               "self_margin": str(out["self_margin"])})

    receipt = {
        "scope": "full-population exact-rational uniform-constant cluster screen on projected C1 packets; not a Lean proof; no ball accepted",
        "seeds": n,
        "global_max_constants": {"t3": str(t3g), "t4": str(t4g), "W": str(wg)},
        "regime_A_global_triple_passes": a_pass,
        "regime_B_uniform_t3t4_per_seed_W_passes": len(ok_global),
        "regime_C_clusters": {
            "K": len(c_rows),
            "seeds_covered": covered,
            "all_seeds_covered": covered == n,
            "clusters": c_rows,
        },
        "reproduction_20261206_fixed_tau": {
            "candidate": "t3=342/100 t4=473/100, per-seed packet tau",
            "protocol": "margins evaluated at each seed's recorded tau (no grid re-optimization), matching the 2026-12-06 seven-packet screen",
            "rows": repro_rows,
        } if reproduction else None,
        "per_seed": {str(s["seed"]): {"W": str(s["W"]), "proj_t3": str(s["proj_t3"]),
                                      "proj_t4": str(s["proj_t4"])}
                     for s in sorted(seeds, key=lambda x: x["seed"])},
        "notes": [
            "grid-tau protocol re-optimizes the 128-point tau grid per candidate: this is the semantics of a generic theorem whose per-seed data module supplies its own tau witness; the 2026-12-06 screen used the recorded tau, which is more conservative",
            "cluster constants are componentwise maxima of members' projected (t3, t4) where the cluster is built by the failure-greedy; the top cluster uses the global maxima, which is >= every member's projected pair",
            "W is per-seed published data, kept as data",
            "pass criterion is solve_direct's: 0<=rate<1 and self_margin>0 and phase_margin>0",
        ],
    }
    receipt_path.write_text(json.dumps(receipt, indent=1) + "\n")
    return receipt


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("projected_dir", type=Path)
    ap.add_argument("base_dir", type=Path)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--reproduction", action="store_true",
                    help="evaluate the 2026-12-06 fixed-tau uniform candidate")
    a = ap.parse_args()
    seeds = []
    for p in sorted(a.projected_dir.glob("Seed*ProjectedPacket.json.gz")):
        seed = int(p.stem[4:8])
        base = a.base_dir / f"Seed{seed:04}DirectTightPacket.json.gz"
        if not base.exists():
            continue
        proj, bp = load(p), load(base)
        if proj["seed"] != seed or bp["seed"] != seed:
            raise ValueError(f"seed index mismatch for {seed}")
        seeds.append(inputs(proj, bp))
    if not seeds:
        raise ValueError("no seed has both projected and base packets")
    receipt = screen(seeds, a.receipt, a.reproduction)
    print("seeds:", receipt["seeds"])
    print("regime A (global triple):", receipt["regime_A_global_triple_passes"])
    print("regime B (uniform t3/t4, per-seed W):", receipt["regime_B_uniform_t3t4_per_seed_W_passes"])
    rc = receipt["regime_C_clusters"]
    print("regime C: K =", rc["K"], "covered =", rc["seeds_covered"], "/", receipt["seeds"])
    for c in rc["clusters"]:
        print("  cluster t3=%s t4=%s size=%d members=%s" %
              (c["t3"], c["t4"], c["size"],
               ",".join(map(str, c["members"][:12])) + ("..." if c["size"] > 12 else "")))


if __name__ == "__main__":
    main()
