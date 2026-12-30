"""Offline validation of the delivered logs and a separate mex check of every control."""
import hashlib, json, sys
from pathlib import Path
home=Path(__file__).resolve().parent
e=home/'Evidence'
src=home/'Lean'
sys.path.insert(0,str(home/'Audit'))
from agentatlas.lean_audit import closure,file
from agentatlas.audit_436 import parse,ALLOW
from agentatlas.store import require
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def load(f):return json.loads(f.read_text(encoding='utf8'))
empty=hashlib.sha256(b'').hexdigest()
def check_main():
 m=load(e/'main'/'independent.json')
 require(m['status']=='PASS' and m['runner']==sha(home/'check.py'),'main build')
 require(closure(src,'CutTwo')==m['inputs'],'changed Lean source')
 require(len(m['steps'])==len(m['inputs'])+4 and set(m['objects'])==set(m['inputs']),'coverage')
 for w in m['steps']:
  require(w['exit']==0 and w['stderr']==empty,w['stage'])
  path=e/'main'/(w['stage']+'.stdout')
  require(w['stdout']==(sha(path) if path.is_file() else empty),str(path))
 replay=(e/'main/replay.stdout').read_text(encoding='utf-8')
 require(m['coverage']==parse(replay,list(m['inputs']),m['requested']),'kernel coverage')
 require('replaying CutTwo with --fresh' in (e/'main/fresh.stdout').read_text(encoding='utf-8'),'official fresh checker')
 require(all(set(q)<=ALLOW for q in m['axioms'].values()),'axioms')
 n=load(e/'extra/extra.json')
 require(n['status']=='PASS' and n['driver']==sha(home/'check_extra.py'),'extra build')
 require(n['base_objects']==m['objects'] and n['base']=='CutTwo','supplement imports')
 require(closure(src,'FiveLast')==(m['inputs']|n['extra']),'changed supplement')
 require({f.relative_to(src) for f in src.rglob('*.lean')}=={file(k) for k in (m['inputs']|n['extra'])},'extraneous module')
 for s in n['runs']:
  require(s['code']==0 and s['stdout']==sha(e/'extra'/(s['label']+'.stdout')),s)
 log=(e/'extra/replay.stdout').read_text(encoding='utf-8')
 require(n['coverage']==parse(log,list(n['extra']),[k for k in n['axioms'] if k.startswith('FifthMask.')]),'supplement replay')
 require(all(set(q)<=ALLOW for q in n['axioms'].values()),'supplement axioms')
 for k in n['axioms']:require(('REPLAY\t' in (replay+log)) and ('\t'+k+'\n' in (replay+log)),k)
 return [m['coverage'],n['coverage']]
def mex(S,N):
 g=[]
 for i in range(N):
  seen={g[i-s] for s in S if i>=s}
  g.append(next(v for v in range(len(S)+1) if v not in seen))
 return g
def check(S,row,z7):
 M=row['M']; p=row['p']; a=row['onset']
 require(M==max(S) and min(S)>0 and len(S)==len(set(S)) and p>0 and a>=0,S)
 g=mex(S,max(a+M+p,M+row.get('trial',0)))
 require(g[a:a+M]==g[a+p:a+p+M],(S,'period'))
 if z7:
  require(len(S)==8 and p%13==0 and all((v==0)==(i%13 in (0,1,7)) for i,v in enumerate(g)),(S,'word'))
 if a:
  require(row['last']==[a-1,g[a-1],g[a-1+p]] and g[a-1]!=g[a-1+p],(S,'onset'))
 else:require(row['last'] is None,S)
 require({t for t in range(1,p) if p%t==0}=={u[0] for u in row['divisors']},S)
 for t,i,u,v in row['divisors']:
  require(a<=i<a+M and g[i]==u and g[i+t]==v and u!=v,(S,t))
 if 'trial' in row:
  q=row['trial']
  bad=next((i for i in range(M) if g[i]!=g[i+q]),None)
  require(bad==row['zeroWindowFirstFailure'] and (q%p==0)==row['trialTailAtOnset'],S)
 return g
def samples():
 r=load(e/'samples.json')
 for row in r['controls']:
  a,h,b,k=[row[t] for t in ['a','r','b','row']]
  S=sorted([2,3,5,8,10 if k<5 else 11,13*a-4,13*h+(2 if k<=2 else 4),13*b+[0,-4,-2,-4,-2,2][k]])
  require(S==row['S'],row)
  check(S,row,True)
 r41=r['R41']
 g=check(r41['moves'],r41['ordinary'],False)
 f=lambda n:(0x940940942502501509405425425095095094254250250>>(2*(n%90)))%4
 for i in range(127,217):
  opts={f(i-s) for s in r41['moves']}
  require(f(i) not in opts and set(range(f(i)))<=opts,i)
 require(next(i for i in range(127) if g[i]!=f(i))==2 and g[2]==0 and f(2)==1,'initial state')
 return len(r['controls'])+1
if __name__=='__main__':
 count=samples()
 if '--cases-only' not in sys.argv:
  print(check_main())
  if (home/'SHA256SUMS.txt').exists():
   for line in (home/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
    h,f=line.split('  ',1);path=(home/f).resolve()
    require(path.is_relative_to(home) and sha(path)==h,f)
 print('PASS. Independently checked controls:',count)

