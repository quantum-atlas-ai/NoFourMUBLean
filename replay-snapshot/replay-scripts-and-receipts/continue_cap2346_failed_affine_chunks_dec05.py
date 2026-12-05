from continue_proofs_dec03 import t, build

project = t/'group00-geometry-qa'
prefix = 'MUB6Joint.PilotBox.Cap2346AffineResidual.'
build('group00-2346-exact-affine-error-from-the-physical-coefficients', project, [prefix+'PhysicalPrediction'], 4)
build('group00-2346-original-cap-residual-six-chunks-retry', project,
      [prefix+f'Chunk{i:03}' for i in (18,44,62,79,88,143)], 8)
build('group00-2346-cap-published-affine-residual-bounded', project, [prefix+'RealBound'], 8)
build('group00-2346-on-original-cap-affine-predictor-residual', project, [prefix+'PredictorResidual'], 8)
