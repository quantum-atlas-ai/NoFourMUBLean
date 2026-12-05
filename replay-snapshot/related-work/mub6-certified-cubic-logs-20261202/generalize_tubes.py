from pathlib import Path
p=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
cal='WholeBall.Seed0.calibrated'
params='(limits : WholeBall.Bounds) (ok : limits.passes = true)'
frame='(frameSize : (NormalBasis.frameBound : ℝ) = (limits.x : ℝ))'
def replace_thm(name, old, end, new, args, call, process, desc):
 f=p/('SeedAtlas'+name+'.lean');s=f.read_text()
 a=s.index('theorem '+old+' '); b=s.index(end,a); part=s[a:b].rstrip()
 hdr, proof=part.split(' := by\n',1)
 head=hdr.replace('theorem '+old+' ', 'theorem '+new+' '+args+' ',1).replace(cal+'.','limits.')
 block=head+' := by\n'+process(proof)+'\n\n/-- '+desc+' -/\n'+hdr+' :=\n  '+call+'\n\n'
 f.write_text(s[:a]+block+s[b:])
def matched(t):
 t=t.replace('  let b := '+cal+'\n  have ok := '+cal+'_passes\n','')
 t=t.replace('(b.', '(limits.').replace(' b.unique_projected_zero',' limits.unique_projected_zero')
 a=t.index('  obtain ⟨f,hf,fc,fa⟩'); b=t.index('  let G :=',a)
 return t[:a]+'''  obtain ⟨f,hf,fc,fa⟩ := limits.analytic_graph ok (projectionWith conv w q u h)
    (fun _ _ _ _ => (joint_smooth _ _ _ _ _).contDiffAt) jac res
'''+t[b:]
replace_thm('MatchedChart','calibrated_physical_chart_with','/-- The first-column-relative', 'physical_chart_in_bounds',params,'physical_chart_in_bounds '+cal+' '+cal+'_passes conv w q u h actual jac res ct same shape valid',matched,'The physical chart for the original calibrated normal tube.')
replace_thm('JoinedSeedGerm','whole_ball_from_seed_blocks_with','theorem whole_ball_from_seed_blocks (','seed_blocks_in_bounds',params,'seed_blocks_in_bounds '+cal+' '+cal+'_passes conv w q u h theta b c d centerPhase jac res hc pc base pc0 fixed physical seeds',lambda t:t.replace('calibrated_physical_chart_with conv','physical_chart_in_bounds limits ok conv'),'Use the published seed blocks with the original calibrated tube.')
def phase(t):
 t=t.replace('  let b := '+cal+'\n','').replace('b.tau','limits.tau').replace('b.x','limits.x').replace('b.direct','limits.direct').replace('b.r','limits.r').replace('b.beta','limits.beta').replace('b.stored_phase_error '+cal+'_passes','limits.stored_phase_error ok')
 return t.replace('  have xeq : (frameBound:ℝ) = (limits.x:ℝ) := rfl\n','').replace('← xeq','← frameSize')
replace_thm('MatchedPhaseError','phase_error','#print axioms phase_error','phase_error_in_bounds',params+' '+frame,'phase_error_in_bounds '+cal+' '+cal+'_passes rfl q storedCenter u storedU h p z tube h2 center first',phase,'The phase estimate specialized to the original calibrated normal tube.')
def center(t):
 t=t.replace('  let b := '+cal+'\n','').replace('b.tau','limits.tau').replace('b.unique_projected_zero '+cal+'_passes','limits.unique_projected_zero ok')
 return t.replace('by norm_num [b,'+cal+']','by\n    have h := ok\n    simp only [WholeBall.Bounds.passes, decide_eq_true_eq] at h\n    exact_mod_cast h.2.1.le')
replace_thm('SourceEnclosure','correction_at_center_with','theorem correction_at_center (','center_in_bounds',params,'center_in_bounds '+cal+' '+cal+'_passes conv w q u h jac res center z tube candidate',center,'Identify the normal correction at zero in the original calibrated tube.')
f=p/'SeedAtlasSourceEnclosure.lean';s=f.read_text()
a=s.index('abbrev AnchoredEnclosureContract ');b=s.index('set_option maxHeartbeats',a)
s=s[:a]+s[a:b].replace('abbrev AnchoredEnclosureContract ', 'abbrev BoundedEnclosure (limits : WholeBall.Bounds) ').replace(cal+'.','limits.')+'''/-- The original first-seed enclosure contract. -/
abbrev AnchoredEnclosureContract := BoundedEnclosure WholeBall.Seed0.calibrated

'''+s[b:]
a=s.index('theorem certified_enclosure (');b=s.index('/-- The direct perturbation',a)
t=s[a:b].replace('theorem certified_enclosure (','theorem enclosure_in_bounds '+params+' '+frame+'\n    (',1).replace('AnchoredEnclosureContract conv','BoundedEnclosure limits conv').replace('whole_ball_from_seed_blocks_with conv','seed_blocks_in_bounds limits ok conv').replace(cal+'.r','limits.r').replace('have v := '+cal+'_passes','have v := ok').replace('correction_at_center_with conv','center_in_bounds limits ok conv').replace('MatchedPhaseError.phase_error P','MatchedPhaseError.phase_error_in_bounds limits ok frameSize P')
f.write_text(s[:a]+t+'''/-- Apply the original contraction and phase budgets to the anchored chart. -/
theorem certified_enclosure (conv : RowConvention) : AnchoredEnclosureContract conv :=
  enclosure_in_bounds WholeBall.Seed0.calibrated WholeBall.Seed0.calibrated_passes rfl conv

'''+s[b:])
