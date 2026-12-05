"""Instantiate the real center tangent checks at each released parameter chart."""
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import build, t

branch = t.parent / "mub6-fourier-sc175-20261204"
sys.path.insert(0, str(branch / "pursuits/mub6/experiments"))
from check_fourier_group00_tangent import dyadic_rows, read_atlas
from export_fourier_wholeball_scalar_rows import published_indices

project = t / "group00-geometry-qa"
pilot = project / "MUB6Joint/PilotBox"
prefix = "MUB6Joint.PilotBox."
q_prefix = "QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures"
records = t / "all-original-fourier-physical-tangent-inputs-dec05.json"


def matrix(rows):
    return "Matrix.of ![\n    " + ",\n    ".join(
        "![" + ", ".join(f"({a.numerator}/{a.denominator})" for a in row) + "]"
        for row in rows
    ) + "]"


def replace_once(source, pattern, text, flags=0):
    content, count = re.subn(pattern, lambda _: text, source, flags=flags)
    assert count == 1, (pattern, count)
    return content


def named(name, contents):
    path = project / name
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_file():
        assert path.read_bytes() == contents, path
    else:
        path.write_bytes(contents)
    return sha256(contents).hexdigest()


def render(index, group, text):
    text = text.replace("2346", str(index)).replace("Group00.seed", f"{group}.seed")
    return text.replace("FourierSeedEnclosures.Group00", f"FourierSeedEnclosures.{group}").replace(
        f"MUB6Joint.PilotBox.Seed{index}", f"MUB6Joint.PilotBox.PublishedCenters.Seed{index}"
    )


def stage():
    source = read_atlas()
    arithmetic = (pilot / "TangentArithmetic2346.lean").read_text()
    control = (pilot / "TangentControl2346.lean").read_text()
    binding = (pilot / "PublishedCenters/Linear2681.lean").read_text()
    frames = json.loads(records.read_bytes())["seeds"]
    ordered = published_indices()
    assert len(ordered) == 97
    targets = {}
    receipts = {}
    for pos, i in enumerate(ordered):
        data = frames[str(i)]
        inv = data["left_inverse_numerators"]
        a2 = Fraction(data["inverse_squared"])
        assert data["left_inverse_denominator"] == 2**16
        assert a2 == Fraction(sum(a*a for row in inv for a in row), 2**32)
        cap = isqrt(a2.numerator // a2.denominator)
        cap += a2 != cap**2
        den = max(16, cap)*65536
        assert a2 <= cap**2 and Fraction(data["tangent_residual_squared"])*den**2 <= 1
        assert data["standard_bounds"]["tangent_change"] and data["standard_bounds"]["identity_defect"]
        assert cap*65536 <= den
        if pos < 4 or 16 <= pos < 20:
            # The first four arithmetic modules and the Group04 consumer already use a valid cap of 16.
            assert cap <= 16
            continue
        group = f"Group{pos//4:02}"
        coordinate = Path(q_prefix) / f"{group}.lean"
        named(coordinate, (branch / coordinate).read_bytes())
        caps = data["identity_defect_row_caps"]
        assert len(caps) == 21 and all(x >= 0 for x in caps) and sum(caps)*2048**2 <= 2**40
        corner = matrix(dyadic_rows(source[i]["Mth"], 4, 4))
        a = render(i, group, arithmetic).replace("import MUB6Joint.PilotBox.Group00FrameData\n", "")
        a = replace_once(a, rf"^private def m := MUB6Joint\.PilotBox\.Group00FrameData\.frame{i}$",
            "/-- Original rational parameter coordinates for the released tangent. -/\n"
            + f"def frameCorners : Matrix (Fin 4) (Fin 4) ℚ := {corner}\n\nprivate abbrev m := frameCorners",
            flags=re.M)
        a = replace_once(a, r"def inverse : Inverse := Matrix.of !\[\n.*?(?=\n\n/-- Squared Frobenius)",
            "def inverse : Inverse := " + matrix(inv), flags=re.S)
        a = replace_once(a, r"def caps : Fin 21 → ℤ := !\[.*?\]",
            "def caps : Fin 21 → ℤ := ![" + ", ".join(map(str, caps)) + "]")
        a = replace_once(a, r"≤ 16\^2 \* inverseScale\^2", f"≤ {cap}^2 * inverseScale^2")
        a = a.replace("1048576", str(den)).replace("sixteen", "the recorded integer cap")
        c = replace_once(render(i, group, control), rf"private abbrev m := Group00FrameData\.frame{i}",
            f"private abbrev m := TangentArithmetic.Seed{i}.frameCorners")
        c = c.replace("sixteen", "the recorded integer cap").replace("≤ 16 * ‖x‖", f"≤ {cap} * ‖x‖")
        c = c.replace("apply action a 16 (by norm_num)", f"apply action a {cap} (by norm_num)")
        c = c.replace("1048576", str(den))
        line = binding.replace("2681", str(i)).replace("Group04.seed", f"{group}.seed")
        line = line.replace("≤ 16)).trans", f"≤ {cap})).trans")
        line = line.replace('  rw [← mul_assoc]\n  norm_num\n', '  rw [← mul_assoc]\n  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg p)\n')
        files = [
            (f"TangentArithmetic{i}.lean", a), (f"TangentControl{i}.lean", c),
            (f"PublishedCenters/Linear{i}.lean", line),
        ]
        receipts[str(i)] = {file: named(pilot.relative_to(project) / file, body.encode()) for file, body in files}
        targets.setdefault(group, []).append(prefix + f"PublishedCenters.Linear{i}")
    assert sum(map(len, targets.values())) == 89
    (t / "published-real-tangent-source-bindings-dec05.json").write_text(json.dumps(receipts, indent=2) + "\n")
    return targets


if __name__ == "__main__":
    selected = stage()
    build("published-fourier-group01-linear-bounds-on-the-original-centers", project, selected["Group01"], 6)
    for group, targets in selected.items():
        if group != "Group01":
            try:
                build(f"published-fourier-{group.lower()}-linear-bounds-on-the-original-centers", project, targets, 6)
            except RuntimeError as exc:
                print(group, exc, flush=True)
