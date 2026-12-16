from pathlib import Path
import re
d=Path('LiebMasterReductionLean')
r=d.with_suffix('.lean')
a=Path('Audit.lean')
for src,base in [(r,'root'),(a,'audit')]:
 dst=Path('.checks/'+base+'_before_new_targets.txt')
 if not dst.exists():dst.write_text(src.read_text())
old=Path('.checks/root_before_new_targets.txt').read_text()
mods=sorted(p.stem for p in d.glob('*.lean') if ('public import LiebMasterReductionLean.'+p.stem+'\n') not in old and p.stem!='NewTargetCheck')
targets=[]
for m in mods+['MasterCases']:
 if m.startswith(('FiveCase','Solvable')):continue
 s=(d/(m+'.lean')).read_text()
 ns=re.search('^namespace (.*)',s,re.M)[1]
 targets += [ns+'.'+t for t in re.findall(r'^theorem (\S+)',s,re.M)]
targets += ['LiebSubgroup.'+t for t in ['transitive_five','F20_mod_le_per5','S5_irred_corr','A5_irred_corr']]
targets += ['LiebSolvable.'+t for t in ['hasPropertyP_S4','hasPropertyP_s2WrS4','hasPropertyP_wreath_S2','hasPropertyP_wreath_S3','hasPropertyP_wreath_S4','piece2_interiorA_posSemidef','piece3b_krem_posSemidef']]
assert len(targets)==len(set(targets))
Path('.checks/selected_names.txt').write_text('\n'.join(targets)+'\n')
Path('.checks/selected_imports.txt').write_text(''.join('public import LiebMasterReductionLean.'+m+'\n' for m in mods))
(d/'NewTargetCheck.lean').write_text('module\nimport LiebMasterReductionLean.BelowFourteen\n'+''.join('#print axioms '+t+'\n' for t in targets))
print(len(mods),len(targets))
