from pathlib import Path
import sys

for project in [Path('sc175-upper-four-source-joint'), Path(sys.argv[1])]:
    base = project/'MUB6Joint/Mixed'
    if (base/'FourierCoordinates.lean').exists():
        continue
    source = base/'FourierChecked.lean'
    old = source.read_text()
    split = old.index('/-- Every checked source row yields')
    light = old[:split].replace('import MUB6Joint.Mixed.FourierMethod', 'import MUB6Joint.FourierEnclosureGeometry')
    light = light.replace('open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)\n','')
    for name, doc in [('perm', 'The stored permutation in the six-dimensional complex matrix indices.'),
                      ('winds', 'The stored winding in the convention of the physical chart.')]:
        light = light.replace(f'private def {name}', f'/-- {doc} -/\ndef {name}')
    for name, doc in [('margin', 'The checked Fourier margin at the actual center and radius.'),
                      ('tang_bound', 'The checked tangent bound on the original source ball.')]:
        light = light.replace(f'private theorem {name}', f'/-- {doc} -/\ntheorem {name}')
    light += '#print axioms checked_near\nrun_cmd do\n  for ax in ← Lean.collectAxioms ``checked_near do\n    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do\n      throwError "unexpected axiom {ax}"\nend MUB6Joint.MixedFourier\n'
    (base/'FourierCoordinates.lean').write_text(light)
    header = old[:old.index('private abbrev ix')].replace(
        'import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse',
        'import MUB6Joint.Mixed.FourierCoordinates')
    source.write_text(header + old[split:])

    source = base/'FourierChart.lean'
    old = source.read_text()
    start, stop = [old.index(marker) for marker in ['/-- Insert a proved local Stage C method',
                                                   '/-- Install a checked Fourier enclosure']]
    new = old[:stop].replace('import MUB6Joint.Mixed.FourierChecked',
                             'import MUB6Joint.Mixed.FourierCoordinates\nimport MUB6Joint.Mixed.Core')
    new += '#print axioms seedWithMethod\nrun_cmd do\n  for ax in ← Lean.collectAxioms ``seedWithMethod do\n    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do\n      throwError "unexpected axiom {ax}"\nend MUB6Joint.MixedFourier\n'
    (base/'SeedWithMethod.lean').write_text(new)
    source.write_text('import MUB6Joint.Mixed.SeedWithMethod\n' + old[:start]+old[stop:])

    source = base/'SourceRow.lean'
    old = source.read_text()
    start, stop = [old.index(marker) for marker in ['/-- A released Fourier enclosure',
                                                   '/-- Construct the mixed atlas entry']]
    new = old[:stop].replace('import MUB6Joint.Mixed.FourierChart','import MUB6Joint.Mixed.FourierCoordinates')
    new += 'run_cmd do\n  for ax in ← Lean.collectAxioms ``SourceRow.nonsingular do\n    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do\n      throwError "unexpected axiom {ax}"\nend MUB6Joint.MixedFourier\n'
    (base/'SourceData.lean').write_text(new)
    source.write_text('import MUB6Joint.Mixed.SourceData\n'+old[:start]+old[stop:])

    source = base/'AffineCertificate.lean'
    if source.is_file():
        source.write_text(source.read_text().replace('import MUB6Joint.Mixed.SourceRow',
                          'import MUB6Joint.Mixed.SourceData\nimport MUB6Joint.Mixed.SeedWithMethod'))

    source = base/'FourierGroup00Bounds.lean'
    if source.is_file():
        source.write_text(source.read_text().replace('import MUB6Joint.Mixed.FourierChecked',
                                                    'import MUB6Joint.Mixed.FourierCoordinates'))
    source = base/'SourceTube.lean'
    if source.is_file():
        source.write_text('import NoFourMUBs.X.Frame\n'+source.read_text())

