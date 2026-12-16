from pathlib import Path
import re,sys
log=Path(sys.argv[1]).read_text()
p=Path('LiebMasterReductionLean/Solvable'+sys.argv[2]+'.lean')
t=p.read_text()
offs=[0]+[m.end() for m in re.finditer('\n',t)]
for l,c,k in reversed(re.findall('warning: '+str(p)+r':(\d+):(\d+): This simp argument is unused:\n  (.*)',log)):
 if int(l)<int(sys.argv[3]):continue
 i=offs[int(l)-1]+int(c)
 if t[i:i+len(k)]!=k: print('miss',l,c,k);continue
 if re.match(r',\s*',t[i+len(k):]):
  t=t[:i]+re.sub(r'^,\s*','',t[i+len(k):])
 elif re.search(r',\s*$',t[:i]):
  t=re.sub(r',\s*$','',t[:i])+t[i+len(k):]
 else: print('standalone',l,k)
p.write_text(t)
