"""Check the remaining original centers once the complete Group04 consumer passes."""
import json
from time import sleep
from stage_published_fourier_actual_centers_dec05 import accepted
from stage_published_fourier_center_rectangles_dec05 import build, gauges, outer, project


if __name__ == '__main__':
    pilot = 'published-fourier-group04-same-physical-center-and-phase-lift'
    while not accepted(pilot):
        sleep(30)
    ids = list(json.loads(gauges.read_bytes())['records'])
    assert len(ids) == 97
    for offset in range(0, len(ids), 4):
        if offset == 16:
            continue
        group = offset//4
        targets = [f'{outer}.Actual{seed}' for seed in ids[offset:offset+4]]
        build(f'published-fourier-group{group:02}-same-physical-center-and-phase-lift', project, targets, 6)
