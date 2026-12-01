"""Reconstruct the exact first rejecting column or retained source index for each M=12 box."""

import argparse
import gzip
import hashlib
import itertools
import json
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from integer_sieve import EXPONENTS, blocks, phase_table, sift

GRID = 12
ORDER = GRID**5
PARENT_SHA = "9a2ff973a961d102884a3e6af43bdfd564a3fd0b28579b8044c0bf7136c0d5cb"
RETAINED_SHA = "971664f0f492de431b08f7969c3068befb3e2410eaeb9fd144adc6cf09369aea"
PROFILES_SHA = "781c8f99354a263ea9729e29c0ca7666031139fe9e71faef166270b07abae75c"
RAW_SHA = "ceebe62d82bd66f9424e92d28e18f3edc98338b4e9315f586ab861f07cc691b6"
PERMS = tuple(itertools.permutations(range(5)))
PERM_ID = {p: i for i, p in enumerate(PERMS)}
ROOT = Path(__file__).resolve().parents[2]
DEFAULT_PROFILES = ROOT / "notes" / "tao-rejection-profiles.json.gz"


def code(digits, m):
    result = 0
    for v in digits:
        result = result * m + int(v)
    return result


def digits(code_, m):
    return tuple(code_ // m**i % m for i in range(4, -1, -1))


def array_sha(array):
    return hashlib.sha256(
        json.dumps(array.tolist(), separators=(",", ":")).encode()
    ).hexdigest()


def profile_level(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != PROFILES_SHA:
        raise ValueError("changed template archive")
    records = json.loads(gzip.decompress(path.read_bytes()))
    level = next(v for v in records if v["M"] == 12)
    if len(level["profiles"]) != 747 or level["kept_sha256"] != RETAINED_SHA:
        raise ValueError("unexpected M=12 template catalogue")
    return level


@dataclass
class Transport:
    parents: np.ndarray
    retained: np.ndarray
    records: np.ndarray

    def archive_bytes(self):
        # Source arrays retain their published enumeration order; records use the ordinary base-12 ID.
        return (
            b"TAO12MAP1"
            + self.parents.astype("<u2").tobytes()
            + self.retained.astype("<u4").tobytes()
            + self.records.astype("<u4").tobytes()
        )


def reconstruct(profiles_path=DEFAULT_PROFILES):
    level = profile_level(profiles_path)
    index = {r[0]: k for k, r in enumerate(level["profiles"])}
    t, _ = phase_table()
    ax, ay = np.asarray(t, dtype=np.int64).T
    parents, _, _ = sift(next(iter(blocks(None, 6))), 6, ax, ay, {})
    if array_sha(parents) != PARENT_SHA:
        raise ValueError("changed order of retained source parents")
    records = np.zeros(ORDER, dtype=np.uint32)
    retained_groups = []
    amount = 0

    def rejected(m, col, rows):
        nonlocal amount
        if m != 12:
            raise ValueError("unexpected stage")
        shift = 4 * EXPONENTS[:, col]
        for row in rows:
            row = tuple(map(int, row))
            source = code(row, 12)
            translated = tuple(
                (x - int(d)) % 12 for x, d in zip(row, shift, strict=True)
            )
            p = tuple(sorted(range(5), key=translated.__getitem__))
            direct = tuple(translated[i] for i in p)
            reflected = tuple(11 - x for x in reversed(direct))
            neg = reflected < direct
            chosen = reflected if neg else direct
            if neg:
                p = p[::-1]
            k = index[code(chosen, 12)]
            perm = PERM_ID[p]
            # Bits past the tag contain the original column, template, permutation and reflection.
            token = 2 | (col << 2) | (k << 5) | (perm << 15) | (neg << 22)
            if records[source]:
                raise ValueError("source classified twice")
            records[source] = token
            for i, j in enumerate(p):
                lhs = 3 * (2 * row[j] + 1) - 24 * int(EXPONENTS[j, col])
                target = (-1 if neg else 1) * 3 * (2 * chosen[i] + 1)
                w, r = divmod(lhs - target, 72)
                if r or not -1 <= w <= 1:
                    raise ValueError(("invalid original integer match", source, i))
            amount += 1

    for group in blocks(parents, 12):
        survivors, _, _ = sift(group, 12, ax, ay, {}, on_rejections=rejected)
        retained_groups.append(survivors)
    kept = np.concatenate(retained_groups)
    if array_sha(kept) != RETAINED_SHA or len(kept) != 24240 or amount != 216144:
        raise ValueError("published retained list or reject count changed")
    kept_ids = np.array([code(row, 12) for row in kept], dtype=np.uint32)
    for n, source in enumerate(kept_ids):
        if records[source]:
            raise ValueError("retained source already rejected")
        records[source] = 1 | n << 2
    pids = np.array([code(row, 6) for row in parents], dtype=np.uint16)
    parent_set = set(map(int, pids))
    for source, tok in enumerate(records):
        actual_parent = code((x // 2 for x in digits(source, 12)), 6)
        if (actual_parent in parent_set) != bool(tok):
            raise ValueError("original surviving parent mismatch")
    return Transport(pids, kept_ids, records)


def read(archive):
    raw = gzip.decompress(archive.read_bytes())
    if hashlib.sha256(raw).hexdigest() != RAW_SHA:
        raise ValueError("input differs from the full verified M=12 original transport")
    if len(raw) != 9 + 7512 * 2 + 24240 * 4 + ORDER * 4 or raw[:9] != b"TAO12MAP1":
        raise ValueError("invalid transport archive")
    cursor = 9
    arrays = []
    for dtype, n in (("<u2", 7512), ("<u4", 24240), ("<u4", ORDER)):
        a = np.frombuffer(raw, dtype=dtype, offset=cursor, count=n)
        arrays.append(a)
        cursor += a.nbytes
    return Transport(*arrays)


def witness(data, profiles, source):
    if not 0 <= source < ORDER:
        raise ValueError("outside the five-dimensional M=12 grid")
    token = int(data.records[source])
    raw = digits(source, 12)
    if not token:
        return {
            "raw_id": source,
            "digits": raw,
            "kind": "parent_rejected",
            "parent_id": code((x // 2 for x in raw), 6),
        }
    if token % 4 == 1:
        slot = token >> 2
        if int(data.retained[slot]) != source:
            raise ValueError("bad retained slot")
        return {
            "raw_id": source,
            "digits": raw,
            "kind": "retained",
            "published_slot": slot,
        }
    if token % 4 != 2:
        raise ValueError("unknown record tag")
    col = (token >> 2) & 7
    idx = (token >> 5) & 1023
    p = PERMS[(token >> 15) & 127]
    neg = bool(token >> 22)
    d = digits(profiles[idx][0], 12)
    winding = []
    for i, j in enumerate(p):
        rhs = (1 - 2 * int(neg)) * 3 * (2 * d[i] + 1)
        w, r = divmod(3 * (2 * raw[j] + 1) - 24 * int(EXPONENTS[j, col]) - rhs, 72)
        if r:
            raise ValueError("template did not reconstruct the original digits")
        winding.append(w)
    return {
        "raw_id": source,
        "digits": raw,
        "kind": "rejected",
        "column": col,
        "template": idx,
        "template_digits": d,
        "permutation": p,
        "conjugate": neg,
        "winding": winding,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="action", required=True)
    mk = sub.add_parser("replay")
    mk.add_argument("output", type=Path)
    ex = sub.add_parser("lookup")
    ex.add_argument("archive", type=Path)
    ex.add_argument("source", type=int)
    args = cli.parse_args()
    if args.action == "replay":
        data = reconstruct()
        raw = data.archive_bytes()
        if hashlib.sha256(raw).hexdigest() != RAW_SHA:
            raise ValueError("replayed M=12 transport differs from the retained full archive")
        args.output.write_bytes(gzip.compress(raw, mtime=0))
        print(
            json.dumps(
                {
                    "parents": len(data.parents),
                    "retained": len(data.retained),
                    "originals": len(data.records),
                    "raw_sha256": hashlib.sha256(raw).hexdigest(),
                    "gzip_sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
                }
            )
        )
    else:
        print(
            json.dumps(
                witness(
                    read(args.archive),
                    profile_level(DEFAULT_PROFILES)["profiles"],
                    args.source,
                )
            )
        )
