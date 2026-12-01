"""Prepare a frozen, resumable Gitea verification branch without dispatching any jobs."""

import argparse
import gzip
import hashlib
import io
import json
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
NOTES = ROOT / "pursuits/mub6/notes"
BASEFILE = "pursuits/mub6/notes/tao-original-refinements"
IMPORT = re.compile(r"^(?:public )?import (\S+)\s*$")
LANE = "mub6-tao-profiles"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def direct_checkout(lane):
    """Enter the protected per-lane repository using only the authoritative OQ Git host."""
    if not re.fullmatch(r"mub6-[a-z0-9-]+", lane):
        raise ValueError("invalid exclusive checkout name")
    raw = git_bytes("9b481f75858d438c4850ff317615abbd5f01d58e", ".gitea/scripts/runner-checkout.sh")
    if sha(raw) != "1d19cba87fba4cd446b0a964a83917207f6fff62c83a287d67c84eba1f777e8c":
        raise ValueError("changed shared checkout implementation")
    body = raw.decode()
    from_bootstrap = 'head_sha=$(git rev-parse HEAD)\n[[ "$head_sha" == "$GITHUB_SHA" ]]'
    from_event = 'head_sha="$GITHUB_SHA"\n[[ "$head_sha" =~ ^[0-9a-f]{40}$ ]]'
    checkout = 'git checkout --quiet --detach --force "$head_sha"'
    if body.count(from_bootstrap) != 1 or body.count(checkout) != 1:
        raise ValueError("unexpected shared checkout bind points")
    body = body.replace(from_bootstrap, from_event).replace(
        checkout, checkout + '\n[[ "$(git rev-parse HEAD)" == "$GITHUB_SHA" ]]'
    )
    lines = ["enter_oq_checkout() {", *("  " + line for line in body.splitlines()), "}",
             "enter_oq_checkout " + lane, "unset -f enter_oq_checkout"]
    return "\n".join("          " + line if line.strip() else "" for line in lines)


def remote_workflow(count, *, name="Verify complete Tao refinements", group="oq-mub6-refined-serial", lane=LANE, index="TAO_JOB_INDEX", memory_mib=3072, prepare_only=False):
    first = f"""name: {name}
on:
  workflow_dispatch:
    inputs:
      resume_from:
        description: First unfinished zero-based batch, with earlier job receipts in the locked checkout
        required: false
        default: '0'
concurrency:
  group: {group}
  cancel-in-progress: false
permissions:
  contents: read
jobs:
"""
    steps = """    steps: &refinement_steps
      - name: Acquire the authoritative OQ source and replay the named modules
        shell: bash
        run: |
          set -euo pipefail
          [[ "$MUB6_RESUME_FROM" =~ ^[0-9]+$ ]]
          @INDEX@=$((10#$@INDEX@ + 10#$MUB6_RESUME_FROM))
          export @INDEX@
          printf 'MUB6_ORIGINAL_BATCH %s\\n' "$@INDEX@"
          @CHECKOUT@
          if [[ -d "$runner_home/elan/bin" ]]; then export PATH="$runner_home/elan/bin:$PATH"; fi
          export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$runner_home/lake-cache}"
          export MATHLIB_CACHE_DIR="${MATHLIB_CACHE_DIR:-$runner_home/xdg-cache/mathlib}"
          export QATLIB_PKG_MIRROR="${QATLIB_PKG_MIRROR:-$runner_home/pkg-mirror}"
          export LAKE_ARTIFACT_CACHE=true QATLIB_OQ_CI_CONTENT_PREPARE=1
          export GITEA_HOST=git.chenzhaoyun.com
          export QATLIB_MEMORY_BUDGET=3221225472 QATLIB_JOBS=1 QATLIB_LEAN_THREADS=1
          mkdir -p "$LAKE_CACHE_DIR" "$MATHLIB_CACHE_DIR"
          venv="$RUNNER_TEMP/mub6-refined-tools"
          python3 -m venv "$venv"
          "$venv/bin/python" -m pip install --disable-pip-version-check --no-input hatchling
          "$venv/bin/python" python/install_tools.py --no-build-isolation
          export PATH="$venv/bin:$PATH"
          python .gitea/scripts/refined_job.py stage
          if ! python .gitea/scripts/refined_job.py ready "$@INDEX@"; then
            python .gitea/scripts/mub6-private-cache.py
            if ! qatlib-env --project . prepare --jobs 1 --lean-threads 1 --memory-budget 2GiB > "$RUNNER_TEMP/mub6-refined-prepare.log" 2>&1; then
              tail -c 2500 "$RUNNER_TEMP/mub6-refined-prepare.log"
              grep -Eq 'WORKSPACE_FAILED: [0-9]+ cold modules exceed configured limit' "$RUNNER_TEMP/mub6-refined-prepare.log"
            fi
          fi
          python .gitea/scripts/refined_job.py run "$@INDEX@"
          python .gitea/scripts/mub6-private-cache.py --release-job || echo MUB6_PRIVATE_RELEASE_UNAVAILABLE >&2
        env:
          QATLIB_OQ_TOOLS_GH_PROXY: https://ghfast.top/
          QATLIB_GITHUB_PREFIX: https://ghfast.top/
          GIT_PAGER: cat
          PAGER: cat
          GITEA_TOKEN: ${{ github.token }}
          GIT_TERMINAL_PROMPT: '0'
          QATLAS_JOBS: '1'
          QATLAS_LEAN_THREADS: '1'
          QATLAS_MEMORY_BUDGET: '3221225472'
          QATLAS_POOL_BUDGET_MIB: '24576'
          QATLAS_POOL_CPU: '4'
"""
    steps = steps.replace("          @CHECKOUT@", direct_checkout(lane)).replace("@INDEX@", index)
    if not 1024 <= memory_mib <= 3072:
        raise ValueError("unsupported runner allocation")
    steps = steps.replace("3221225472", str(memory_mib * 1024**2))
    if prepare_only:
        steps = steps.replace("python .gitea/scripts/mub6-private-cache.py\n",
                              "python .gitea/scripts/mub6-private-cache.py --prepare-only\n")
    parts = [first]
    for i in range(count):
        parts.append(f"  batch{i:03}:\n")
        if i:
            parts.append(f"    needs: batch{i - 1:03}\n")
        # Active slots are contiguous from zero. Gitea 1.x otherwise propagates two
        # leading skipped prerequisites to every subsequent job.
        condition = f"success() && fromJSON(github.event.inputs.resume_from || '0') < {count-i}"
        parts.extend(
            [
                "    if: ${{ " + condition + " }}\n",
                "    runs-on: qatlas-oq-build\n",
                "    timeout-minutes: 60\n",
                f"    env:\n      {index}: '{i}'\n",
                "      MUB6_RESUME_FROM: \"${{ github.event.inputs.resume_from || '0' }}\"\n",
                steps if not i else "    steps: *refinement_steps\n",
            ]
        )
    return "".join(parts)


def tao_workflow(count):
    return remote_workflow(count, memory_mib=2816, prepare_only=True)


def release_after_job(template):
    marker = 'if "--after-stage" in sys.argv:'
    if template.count(marker) != 1:
        raise ValueError("unexpected private release entry point")
    return template.replace(marker, 'if "--release-job" in sys.argv:\n    release_private_checkout()\n    headroom()\n    sys.exit(0)\n\n' + marker)


def tao_cache_helper(template):
    lower = "MINIMUM = 4096" if "MINIMUM = 4096" in template else "MINIMUM = 3072"
    if template.count(lower) != 1 or LANE not in template:
        raise ValueError("unexpected frozen Tao private-cache template")
    chosen = ('MINIMUM = 2048 if "--prepare-only" in sys.argv else '
              'int(os.environ.get("QATLIB_MEMORY_BUDGET", "2952790016")) // 1024**2')
    return release_after_job(template.replace(lower, chosen).replace("if headroom() < 4096:", "if headroom() < MINIMUM:"))


def git_bytes(commit, relative):
    result = subprocess.run(
        ["git", "show", f"{commit}:{relative}"],
        cwd=ROOT,
        capture_output=True,
        check=True,
    )
    return result.stdout


def clean_bundle(files):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w") as archive:
        for name, data in sorted(files.items()):
            entry = tarfile.TarInfo(name)
            entry.mode = 0o644
            entry.size = len(data)
            entry.mtime = 0
            archive.addfile(entry, io.BytesIO(data))
    return gzip.compress(stream.getvalue(), mtime=0)


def assemble(output, numerical_verifier):
    from compact_sieve import export_batches
    from refined_kernel_plan import PREFIX, materialize

    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    scripts = output / ".gitea/scripts"
    workflows = output / ".gitea/workflows"
    scripts.mkdir(parents=True, exist_ok=True)
    workflows.mkdir(parents=True, exist_ok=True)
    prefix = "QatlibOpenQuestions/OpenQuestions/MUB6/"
    science = {}
    generated = {}
    with tempfile.TemporaryDirectory(prefix="tao-kernel-package-") as temporary:
        scratch = Path(temporary)
        numeric = scratch / "TaoProfiles"
        suite = scratch / "TaoRefinedSuite"
        source_rows = json.loads(
            gzip.decompress((NOTES / "tao-rejection-profiles.json.gz").read_bytes())
        )
        export_batches(source_rows, numeric, 384)
        if sha((numeric / "inputs.json").read_bytes()) != "65f26dcc97f5b211faa01e09ba5dedbf9cd65a279dfbb06f2f4b4bbc7dd93b37":
            raise ValueError("different numerical-batch manifest from the fixed original verifier")
        schedule = materialize(NOTES / "tao-original-refinements", suite)
        fixed_schedule = (
            NOTES / "tao-original-refinements/kernel-schedule.json"
        ).read_bytes()
        if json.loads(fixed_schedule) != schedule:
            raise ValueError(
                "reconstructed scheduler differs from the scientific record"
            )
        candidates = {
            prefix + d.name + "/" + f.name: f.read_bytes()
            for d in [numeric, suite]
            for f in d.glob("*.lean")
        }
        warmup = {str(i): [PREFIX + f".TaoM12OriginalRange{i}"] for i in range(8)}
        warmup["8"] = [PREFIX + ".TaoM12FullPhysical"]
        warmup["9"] = [PREFIX + ".TaoUnbiasedTerminal"]
        roots = [x["module"] for x in schedule["inputs"]] + [
            m for group in warmup.values() for m in group
        ]
        visited = set()

        def visit(module):
            if module in visited:
                return
            visited.add(module)
            name = module.replace(".", "/") + ".lean"
            if name in candidates:
                data = candidates[name]
                generated[name] = data
            else:
                data = git_bytes(head, name)
                science[name] = sha(data)
            for line in data.decode().splitlines():
                im = IMPORT.match(line)
                if im and im[1].startswith("QatlibOpenQuestions."):
                    visit(im[1])

        for mod in roots:
            visit(mod)
    extras = [
        BASEFILE + "/kernel-schedule.json",
        BASEFILE + "/refined-transport.json",
        *[BASEFILE + f"/m{m}-original-transport.bin.gz" for m in (24, 48, 96)],
        "pursuits/mub6/notes/tao-m12-original-transport.bin.gz",
        "pursuits/mub6/notes/tao-rejection-profiles.json.gz",
        "pursuits/mub6/experiments/tao-clique/graph.json",
        "lake-manifest.json",
        "lean-toolchain",
        "qatlib-env.toml",
        "python/pyproject.toml",
    ]
    for name in extras:
        science[name] = sha(git_bytes(head, name))
    bundle = clean_bundle(generated)
    file = "tao-refined-sources.tar.gz"
    (scripts / file).write_bytes(bundle)
    scoped = git_bytes(numerical_verifier, "lakefile.toml")
    (output / "lakefile.toml").write_bytes(scoped)
    lock = {
        "scientific_head": head,
        "schedule_sha256": sha(fixed_schedule),
        "bundle": file,
        "bundle_sha256": sha(bundle),
        "scoped_lake_sha256": sha(scoped),
        "science_files": science,
        "generated": {k: sha(v) for k, v in generated.items()},
        "original_numerical_verifier": numerical_verifier,
        "warmup": warmup,
    }
    (scripts / "refined-inputs.json").write_bytes(canonical(lock))
    (scripts / "refined_job.py").write_bytes(
        git_bytes(head, "pursuits/mub6/experiments/tao-clique/refined_job.py")
    )
    helper = git_bytes(
        numerical_verifier, ".gitea/scripts/mub6-private-cache.py"
    ).decode()
    if LANE not in helper:
        raise ValueError("use only the exclusive numerical lane helper")
    helper = tao_cache_helper(helper)
    (scripts / "mub6-private-cache.py").write_text(helper)
    (workflows / "build.yml").write_text(tao_workflow(len(schedule["jobs"])))
    return lock


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--numerical-verifier", default="7ecff95b82")
    args = cli.parse_args()
    lock = assemble(args.output, args.numerical_verifier)
    print(
        "scientific",
        lock["scientific_head"],
        "generated",
        len(lock["generated"]),
        "bundle SHA256",
        lock["bundle_sha256"],
    )
