"""Stage or replay one source-hash-bound job in the exclusive OQ numerical-profile checkout."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from datetime import UTC, datetime
from pathlib import Path

HERE = Path(".gitea/scripts")
LOCK = HERE / "refined-inputs.json"
SCOPE = Path(".lake/mub6-exact-sources")
SCHEDULE = Path("pursuits/mub6/notes/tao-original-refinements/kernel-schedule.json")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def canonical(obj):
    return (json.dumps(obj, separators=(",", ":"), sort_keys=True) + "\n").encode()


def checked_relative(name):
    p = Path(name)
    if p.is_absolute() or ".." in p.parts or not p.parts:
        return False
    return p.suffix == ".lean" and p.parts[0] in ("QatlibOpenQuestions", "verification")


def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    work = path.with_suffix(path.suffix + ".new")
    work.write_bytes(data)
    os.replace(work, path)


def input_lock():
    lock = json.loads(LOCK.read_text())
    schedule = Path(lock.get("schedule_path", SCHEDULE))
    if digest(schedule) != lock["schedule_sha256"]:
        raise ValueError("schedule is not the fixed full-domain manifest")
    if digest(Path("lakefile.toml")) != lock["scoped_lake_sha256"]:
        raise ValueError("unexpected named scope Lake configuration")
    return lock, json.loads(schedule.read_text())


def stage(lock):
    for root_path, sha in lock["science_files"].items():
        src = Path(root_path)
        if digest(src) != sha:
            raise ValueError(f"changed scientific input: {src}")
        if checked_relative(root_path):
            target = SCOPE / src
            if not target.exists() or digest(target) != sha:
                atomic(target, src.read_bytes())
    bundle = HERE / lock["bundle"]
    if digest(bundle) != lock["bundle_sha256"]:
        raise ValueError("changed generated-source archive")
    expected = lock["generated"]
    seen = set()
    with tarfile.open(bundle, "r:gz") as tf:
        for item in tf:
            name = item.name
            if (
                not item.isreg()
                or not checked_relative(name)
                or name not in expected
                or name in seen
            ):
                raise ValueError(f"unexpected archive entry: {name}")
            seen.add(name)
            target = SCOPE / name
            if target.exists() and digest(target) == expected[name]:
                continue
            file = tf.extractfile(item)
            if not file:
                raise ValueError(name)
            data = file.read()
            if hashlib.sha256(data).hexdigest() != expected[name]:
                raise ValueError(f"changed generated module: {name}")
            atomic(target, data)
    if seen != set(expected):
        raise ValueError("incomplete generated module source set")


def target_path(module):
    if not re.fullmatch(
        r"(QatlibOpenQuestions|QatlibOpenQuestionsTests)(\.[A-Za-z0-9_]+)+", module
    ):
        raise ValueError("unexpected Lean target")
    base = Path(*module.split("."))
    return (
        Path("verification") / base
        if module.startswith("QatlibOpenQuestionsTests.")
        else base
    ).with_suffix(".lean")


def object_roots():
    return {
        "workspace": Path.cwd().resolve(),
        "lake_cache": Path(os.environ["LAKE_CACHE_DIR"]).resolve(),
    }


def saved_object(record, module):
    ref = record.get("olean_ref")
    if ref is None:
        return Path(".lake/build/lib/lean") / Path(*module.split(".")).with_suffix(
            ".olean"
        )
    relative = Path(ref["path"])
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError("unsafe recorded Lean object path")
    return object_roots()[ref["root"]] / relative


def module_environment(module, tag):
    env = os.environ.copy()
    memory = env.get("QATLIB_MEMORY_BUDGET", "3221225472")
    if not memory.isdecimal() or not 1024**3 <= int(memory) <= 3 * 1024**3:
        raise ValueError("outside the frozen one-thread runner allocation")
    maximum = int(memory)
    if tag == "TAO_REFINEMENT":
        short = module.rsplit(".", 1)[-1]
        if re.fullmatch(r"TaoM12OriginalRange[0-7]", short):
            maximum = min(maximum, 2048 * 1024**2)
        elif re.fullmatch(r"Range(24|48|96)From[0-9]+", short):
            maximum = min(maximum, 2176 * 1024**2)
        elif re.fullmatch(r"Adapter(24|48|96)From[0-9]+", short):
            maximum = min(maximum, 2688 * 1024**2)
    env["QATLIB_MEMORY_BUDGET"] = env["QATLAS_MEMORY_BUDGET"] = str(maximum)
    return env


def build_object(module, env):
    """Build Lake's actual olean facet, including a direct hit in its native artifact cache."""
    cmd = [
        "qatlib-env",
        "--project",
        ".",
        "run",
        "--no-prepare",
        "--allow-local-heavy",
        "--jobs",
        "1",
        "--lean-threads",
        "1",
        "--memory-budget",
        env["QATLIB_MEMORY_BUDGET"],
        "--",
        "lake",
        "--json",
        "query",
        "+" + module + ":olean",
    ]
    outputs = []
    with tempfile.NamedTemporaryFile(mode="r+", prefix="mub6-olean-rss-") as timing:
        timed = ["/usr/bin/time", "-f", "%M", "-o", timing.name, *cmd]
        with subprocess.Popen(
            timed, stdout=subprocess.PIPE, text=True, env=env
        ) as child:
            for line in child.stdout:
                print(line, end="", flush=True)
                if line.strip().startswith('"'):
                    value = json.loads(line)
                    if isinstance(value, str):
                        outputs.append(Path(value))
            if child.wait():
                raise subprocess.CalledProcessError(child.returncode, cmd)
        timing.seek(0)
        peak_rss = int(timing.read().strip())
    if len(outputs) != 1:
        raise ValueError(
            f"expected one Lake olean facet for {module}, got {len(outputs)}"
        )
    obj = outputs[0].resolve(strict=True)
    if not obj.is_file() or not obj.stat().st_size:
        raise ValueError(f"empty named olean facet for {module}")
    for name, root in object_roots().items():
        if obj.is_relative_to(root):
            return (
                obj,
                {"root": name, "path": obj.relative_to(root).as_posix()},
                peak_rss,
            )
    raise ValueError(f"unexpected Lake artifact root for {module}: {obj}")


def run_module(module, lock, receipts):
    tag = lock.get("receipt_tag", "TAO_REFINEMENT")
    src = target_path(module)
    sha = lock["generated"].get(str(src), lock["science_files"].get(str(src)))
    if not sha or digest(SCOPE / src) != sha:
        raise ValueError(f"unbound named source: {module}")
    mark = receipts / (module + ".json")
    old = json.loads(mark.read_text()) if mark.exists() else {}
    previous_path = saved_object(old, module)
    old_proof = bool(
        old
        and previous_path.is_file()
        and old.get("source_sha256") == sha
        and old.get("olean_sha256") == digest(previous_path)
    )
    print(
        f"{tag}_BEGIN",
        module,
        sha,
        "prior_artifact_bound",
        old_proof,
        flush=True,
    )
    env = module_environment(module, tag)
    subprocess.run(
        [sys.executable, str(HERE / "mub6-private-cache.py")], check=True, env=env
    )
    start = time.monotonic()
    out, ref, peak_rss = build_object(module, env)
    after = time.monotonic()
    result = {
        "module": module,
        "source_sha256": sha,
        "olean_sha256": digest(out),
        "olean_ref": ref,
        "memory_mib": int(env["QATLIB_MEMORY_BUDGET"]) // 1024**2,
        "peak_rss_kib": peak_rss,
        "object_bytes": out.stat().st_size,
        "prior_artifact_bound": old_proof,
        "elapsed_s": round(after - start, 3),
    }
    if (
        old_proof
        and old.get("olean_sha256") == result["olean_sha256"]
        and "first_success" in old
    ):
        result["first_success"] = old["first_success"]
    else:
        result["first_success"] = datetime.now(UTC).isoformat()
    atomic(mark, canonical(result))
    print(
        f"{tag}_MODULE_OK",
        json.dumps(result, separators=(",", ":")),
        flush=True,
    )
    subprocess.run(
        [sys.executable, str(HERE / "mub6-private-cache.py"), "--after-stage"],
        check=True,
        env=env,
    )
    return result


def prepared_predecessor(idx, lock, schedule):
    """A completed predecessor and exact installed Git roots can reuse this private environment."""
    if not 0 < idx < len(schedule["jobs"]):
        return False
    key = hashlib.sha256(canonical(lock)).hexdigest()
    prior = Path(".lake/mub6-refinement-receipts") / key / f"job{idx - 1:03}.json"
    if not prior.is_file():
        return False
    done = json.loads(prior.read_bytes())
    names = (
        lock.get("warmup", {}).get(str(idx - 1), [])
        + schedule["jobs"][idx - 1]["modules"]
    )
    if (
        done.get("verification") != key
        or [v["module"] for v in done["outputs"]] != names
    ):
        return False
    if (
        done.get("job") != idx - 1
        or done.get("scientific_head") != lock["scientific_head"]
    ):
        return False
    for output in done["outputs"]:
        module = output["module"]
        path = target_path(module)
        src_sha = lock["generated"].get(str(path), lock["science_files"].get(str(path)))
        obj = saved_object(output, module)
        if (
            src_sha != output["source_sha256"]
            or not obj.is_file()
            or digest(obj) != output["olean_sha256"]
        ):
            return False
    manifest = Path("lake-manifest.json")
    if digest(manifest) != lock["science_files"][str(manifest)]:
        return False
    for pkg in json.loads(manifest.read_bytes())["packages"]:
        name = pkg["name"].strip("«»")
        if (
            Path(name).name != name
            or pkg.get("type") != "git"
            or not re.fullmatch("[0-9a-f]{40}", pkg["rev"])
        ):
            return False
        directory = Path(".lake/packages") / name
        if not directory.is_dir():
            return False
        head = subprocess.run(
            ["git", "-C", directory, "rev-parse", "HEAD"],
            check=False,
            capture_output=True,
            text=True,
        )
        if head.returncode or head.stdout.strip() != pkg["rev"]:
            return False
    print("MUB6_PINNED_ENVIRONMENT_REUSED", idx, digest(prior), flush=True)
    return True


def run_job(idx, lock, schedule):
    tag = lock.get("receipt_tag", "TAO_REFINEMENT")
    jobs = schedule["jobs"]
    if not 0 <= idx < len(jobs):
        raise ValueError("job outside frozen schedule")
    # Bind receipts to all actual source bytes and the scientific lock, independently of the scheduler SHA.
    key = hashlib.sha256(canonical(lock)).hexdigest()
    receipts = Path(".lake/mub6-refinement-receipts") / key
    receipts.mkdir(parents=True, exist_ok=True)
    previous = receipts / f"job{idx - 1:03}.json"
    if idx and not previous.is_file():
        raise ValueError(f"previous successful receipt missing for job {idx - 1}")
    job = jobs[idx]
    wanted = lock.get("warmup", {}).get(str(idx), []) + job["modules"]
    done = receipts / f"job{idx:03}.json"
    prior_sha = digest(previous) if idx else None
    if done.exists():
        old = json.loads(done.read_text())
        valid = (
            old.get("verification") == key
            and old.get("previous_sha256") == prior_sha
            and [v["module"] for v in old.get("outputs", [])] == wanted
        )
        for record in old.get("outputs", []):
            path = saved_object(record, record["module"])
            source = SCOPE / target_path(record["module"])
            valid = (
                valid
                and path.is_file()
                and digest(path) == record["olean_sha256"]
                and digest(source) == record["source_sha256"]
            )
        if valid:
            print(f"{tag}_REUSED", idx, flush=True)
            print(
                f"{tag}_JOB_OK",
                digest(done),
                canonical(old).decode().rstrip(),
                flush=True,
            )
            return
    outputs = []
    for module in wanted:
        outputs.append(run_module(module, lock, receipts))
    result = {
        "verification": key,
        "scientific_head": lock["scientific_head"],
        "run": os.environ.get("GITHUB_RUN_ID"),
        "job": idx,
        "level": job["level"],
        "start": job["start"],
        "stop": job["stop"],
        "previous_sha256": prior_sha,
        "outputs": outputs,
    }
    done = receipts / f"job{idx:03}.json"
    atomic(done, canonical(result))
    print(
        f"{tag}_JOB_OK",
        digest(done),
        canonical(result).decode().rstrip(),
        flush=True,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=["stage", "ready", "run"])
    cli.add_argument("index", type=int, nargs="?")
    a = cli.parse_args()
    lock, schedule = input_lock()
    if a.action == "stage":
        stage(lock)
        print(
            lock.get("receipt_tag", "TAO_REFINEMENT") + "_SCHEDULE",
            lock["scientific_head"],
            len(schedule["jobs"]),
            lock["schedule_sha256"],
            flush=True,
        )
    else:
        if a.index is None:
            cli.error("run requires the fixed job index")
        if a.action == "ready":
            sys.exit(0 if prepared_predecessor(a.index, lock, schedule) else 1)
        run_job(a.index, lock, schedule)
