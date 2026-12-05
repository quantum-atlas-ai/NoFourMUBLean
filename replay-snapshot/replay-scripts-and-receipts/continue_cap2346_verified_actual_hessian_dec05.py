from time import sleep
from continue_proofs_dec03 import t, build


def accepted(key):
    log = t/(key+'.log')
    marker = log.with_suffix('.exit')
    return (log.is_file() and marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and marker.read_text().strip() == '0')


if __name__ == '__main__':
    inputs = ['group00-2346-weighted-hessian-at-physical-predictor',
              'group00-2346-normal-hessian-original-physical-center']
    while not all(map(accepted, inputs)):
        sleep(25)
    build('group00-2346-weighted-hessian-at-the-original-ball', t/'group00-geometry-qa',
          ['MUB6Joint.PilotBox.Cap2346ActualHessian'], 4)
