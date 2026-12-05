from time import sleep
from continue_proofs_dec03 import t, build


def accepted(key):
    log = t / (key + '.log')
    marker = log.with_suffix('.exit')
    return (log.is_file() and marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and marker.read_text().strip() == '0')


if __name__ == '__main__':
    inputs = ['group00-2346-the-original-cap-consumes-the-physical-predictor',
              'group00-2346-corrected-weighted-jet-budget']
    while not all(map(accepted, inputs)):
        sleep(25)
    build('group00-2346-original-cap-uses-the-corrected-weighted-jet-budget', t/'group00-geometry-qa',
          ['MUB6Joint.PilotBox.Cap2346AffineResidual.CorrectedTransfer'], 4)
