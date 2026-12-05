"""Replay each remaining group of analytic completions after the real pilot."""
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build, t

prefix = "QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms"
project = t / "oq-mub6-70cd56c9"
sources = project / Path(*prefix.split("."))


def main():
    pilot = t / "published-group04-actual-Hadamard-germs.exit"
    pilot_log = pilot.with_suffix(".log")
    while not (pilot.is_file() and pilot_log.is_file() and
               pilot.stat().st_mtime_ns >= pilot_log.stat().st_mtime_ns):
        sleep(30)
    if pilot.read_text().strip() != "0":
        raise RuntimeError("The four original Group04 applications need repair.")
    groups = sorted(f.stem for f in sources.glob("Group*.lean"))
    assert len(groups) == 25 and groups[4] == "Group04"
    failed = []
    for group in (g for g in groups if g != "Group04"):
        try:
            build(f"published-actual-Hadamard-germs-{group.lower()}", project, [f"{prefix}.{group}"], 6)
        except RuntimeError as exc:
            failed.append(group)
            print(exc, flush=True)
    if failed:
        raise RuntimeError("Published germ groups needing repair: " + ", ".join(failed))


if __name__ == "__main__":
    main()
