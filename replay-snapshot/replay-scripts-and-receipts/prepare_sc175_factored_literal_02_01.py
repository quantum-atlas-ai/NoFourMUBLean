"""Check the oversized published packed literal after factoring its low block."""
import json
from pathlib import Path
import re
import time

from continue_proofs_dec03 import build, t
from replay_dense_sc175_tail import exact_sources, tag

cell = 'Cell02_01'
primary = t / 'sc175-light-qa'
probe = t / 'sc175-cell0201-factored-literal'
module = 'KernelAtlas.X.SC175.HintParts.Cell02_01.Part024'
relative = Path(*module.split('.')).with_suffix('.lean')
failure_key = 'sc175-isolated-tail-Cell02_01-8gib'


def write(path, payload):
    path.parent.mkdir(exist_ok=True, parents=True)
    if path.exists():
        assert path.read_bytes() == payload, path
    else:
        path.write_bytes(payload)


def replace_lit(source):
    payload = json.loads((t / 'sc175-partitions' / (cell + '.json')).read_bytes())
    words = payload['words']
    bit_width = 62
    numbers = [(int(k), int(v, 16)) for k, v in re.findall(r'def low(\d+) : Nat := 0x([0-9a-f]+)', source)]
    positions = list(reversed([pos for pos, _ in numbers]))
    low, high = 3102, 3528
    assert payload['cell'] == [2, 1] and positions[0] == low and all(0 <= w < 2**bit_width for w in words)
    packed_low = sum(w << (bit_width*j) for j,w in enumerate(words[low:high]))
    for (pos, pack), end in zip(numbers, [high, *(p for p, _ in numbers[:-1])], strict=True):
        assert pack == sum(v << (bit_width*j) for j,v in enumerate(words[pos:end]))
    open_lit = re.search(r'^theorem lit3102 : p3102 = (?P<integer>.+) := by\n  simp only \[.+\] <;> decide \+kernel\n', source, re.M)
    assert open_lit is not None
    frozen_expression = open_lit['integer']
    num_literals = re.findall(r'0x([\da-f]+)', frozen_expression)
    combined = sum(int(v, 16) << (65536*j) for j,v in enumerate(num_literals))
    assert combined == sum(v << (bit_width*j) for j,v in enumerate(words[low:]))
    unfolded = ', '.join(f'p{k}' for k in positions)
    new = f'''theorem lit{low} : p{low} = {frozen_expression} := by
  calc
    p{low} = {packed_low:#x} + (2^{bit_width})^{high-low} * p{high} := by
      simp only [{unfolded}, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc] <;> rfl
    _ = _ := by
      simp only [lit{high}] <;> decide +kernel
'''
    return source[:open_lit.start()] + new + source[open_lit.end():]


def stage_sources():
    for file, payload in exact_sources([tag + '.' + cell]):
        if file == relative:
            payload = replace_lit(payload.decode()).encode()
        write(probe / file, payload)
    for key in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        write(probe / key, (primary / key).read_bytes())


if __name__ == '__main__':
    stage_sources()
    mark, log = (t / (failure_key + suffix) for suffix in ('.exit', '.log'))
    while not (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(20)
    if mark.read_text().strip() == '0':
        raise SystemExit('The original source passed its admitted 8 GiB replay.')
    if 'Part024.lean:298' not in log.read_text():
        raise SystemExit(f'Check the different failing target in {log}')
    build('sc175-02-01-factored-oversized-packed-literal', probe, [module], 4)
