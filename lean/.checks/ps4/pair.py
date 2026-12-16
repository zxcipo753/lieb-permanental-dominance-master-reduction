from pathlib import Path
import re
for p in Path('.checks/ps4').glob('*.lean'):
 if not p.stem.startswith('S2Wr'): continue
 t=p.read_text().replace('public import LiebSolvable.', 'public import LiebMasterReductionLean.Solvable')
 t=t.replace('module\n','module\n\n/- Adapted from zxcipo753/lieb-all-solvable-subgroups-permanental-dominance,\n   commit dc5129320211e616dff2c38dd1829e0087e8d620. See LICENSE-Solvable. -/\n',1)
 t=t.replace('with zero `sorry`','').replace(', zero `native_decide`','').replace('ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms','kernel-checked proofs')
 t=re.sub(r'\bif_pos\b','ite_eq_left',t)
 t=re.sub(r'\bif_neg\b','ite_eq_right',t)
 Path('LiebMasterReductionLean/Solvable'+p.name).write_text(t)
