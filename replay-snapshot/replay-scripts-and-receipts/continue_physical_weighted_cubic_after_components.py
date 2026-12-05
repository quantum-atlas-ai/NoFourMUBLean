"""Check the Cap001 norm lemma once the finite tree and weighted inputs are ready."""
from time import sleep

from continue_proofs_dec03 import t, build

project = t / 'group00-geometry-qa'
target = 'MUB6Joint.PilotBox.Cap2346CubicCap'
checks = (
    'group00-2346-weighted-cubic-cap-first-exact-subdivision',
    'group00-2346-bind-weighted-cubic-columns',
    'group00-2346-original-cap-normalized-directions',
)


def accepted(key: str) -> bool:
    log = t / (key + '.log')
    marker = t / (key + '.exit')
    return log.is_file() and marker.is_file() and (
        marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
        and marker.read_text().strip() == '0'
    )


if __name__ == '__main__':
    while not all(accepted(key) for key in checks):
        sleep(30)
    build('group00-2346-original-cap-physical-weighted-cubic-norm', project, [target + '.PhysicalBound'], 4)
