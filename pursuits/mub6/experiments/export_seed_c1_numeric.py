"""Generate the original per-seed Gram, completion and stored-Jacobian Lean leaves.

The source atlas and the exact per-seed capture digest are checked before
generation. The three generated modules contain candidate proof terms;
only a subsequent Lean build and standard-axiom audit establish the leaves.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from capture_atlas_center_sides import COMMIT
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from export_wholeball_gram import export as gram
from export_wholeball_completion_points import export as completion
from export_wholeball_stored_jacobian import export as stored
from export_wholeball_scalar_bounds import export as scalar

PREFIX = "QatlibOpenQuestions.OpenQuestions.MUB6."


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def generate(bundle, bundle_sha, out, seed, stored_angles_only=False):
    if sha(bundle) != bundle_sha or sha(ATLAS) != EXPECTED_SHA256:
        raise ValueError("unexpected captured bundle or released atlas digest")
    b = json.loads(gzip.decompress(bundle.read_bytes()))
    c = b["center"]
    if not (0 <= seed < 2775 and b["seed"] == c["seed_index"] == seed
            and b["atlas_sha256"] == c["source_atlas_sha256"] == EXPECTED_SHA256
            and c["upstream_commit"] == COMMIT):
        raise ValueError("incorrect released source identity")
    if not (b["gram"]["fixed_component_box_passes"] and b["gram"]["fixed_left_bound_passes"]):
        raise ValueError("released ordinary Gram box requires a different certificate")
    out.mkdir(parents=True, exist_ok=True)
    source = dict(upstream_commit=COMMIT, source_atlas_sha256=EXPECTED_SHA256, seed_index=seed)
    g=out/"GramWitness.json.gz"
    g.write_bytes(gzip.compress(json.dumps({**b["gram"], **source},sort_keys=True).encode(),mtime=0))
    p=out/"CompletionWitness.json"
    p.write_text(json.dumps({**b["completion"],**source},sort_keys=True)+"\n")
    s=out/"ScalarWitness.json"
    s.write_text(json.dumps(b["scalar_witness"],sort_keys=True)+"\n")
    sections = {
        "Gram": (gram(g,seed), ["NormalGram", ["good_box","enclosed_gram"]]),
        "Completion": (completion(p,seed), ["ForcedCompletion", ["residual_test","inverse_size","inverse_residual","forced_in_box"]]),
        "StoredJacobian": (stored(seed,angles_only=stored_angles_only), ["StoredJacobian", ["short_ok","angle_ok","reference_ok"]+([] if stored_angles_only else ["left_ok"])]),
    }
    files=[]
    for kind,(contents,(ns,names)) in sections.items():
        contents=contents.replace("/-!", "import Lean.Util.CollectAxioms\n\n/-!",1)
        contents=contents.replace("@[expose] public section", "@[expose] public section\nset_option autoImplicit false\nset_option warningAsError true")
        decls=[f"QatlibOpenQuestions.MUB6.SeedAtlas.{ns}.Seed{seed}.{name}" for name in names]
        contents+="\nrun_cmd do\n  for decl in ["+", ".join("``"+d for d in decls)+"] do\n    let axs ← Lean.collectAxioms decl\n    Lean.logInfo m!\"{decl}: {axs}\"\n    for ax in axs do\n      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError \"unexpected axiom {ax}\"\n"
        f=out/f"SeedAtlasSeed{seed:04}Numeric{kind}.lean"
        f.write_text(contents)
        files.append(dict(module=PREFIX+f.stem,source_sha256=sha(f),theorems=decls))
    f=out/f"SeedAtlasSeed{seed:04}Scalars.lean"
    f.write_text(scalar(s,seed))
    files.append(dict(module=PREFIX+f.stem,source_sha256=sha(f),theorems=[f"QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed{seed}.source_passes"]))
    manifest=dict(seed=seed,bundle_sha256=bundle_sha,atlas_sha256=EXPECTED_SHA256,modules=files,stored_rank_claim=not stored_angles_only,
                  inputs={f.name:sha(f) for f in (g,p,s)})
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("bundle",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--bundle-sha256",required=True)
    p.add_argument("--seed",required=True,type=int)
    p.add_argument("--stored-angles-only",action="store_true",help="rank must be proved separately at the physical center for direct C1")
    a=p.parse_args()
    print(json.dumps(generate(a.bundle,a.bundle_sha256,a.output,a.seed,a.stored_angles_only),indent=2))
