"""Verify exact object hashes before collecting edges through imported proof terms."""
import json,os,subprocess,hashlib,argparse,tempfile
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def check(cond,msg):
 if not cond:raise RuntimeError(msg)
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--bin',required=True,type=Path)
 ap.add_argument('--built',type=Path,help='optional precompiled stage, hashes must match')
 ap.add_argument('--save',type=Path)
 ap.add_argument('--work',type=Path)
 a=ap.parse_args()
 lean=a.bin.resolve()/('lean.exe' if os.name=='nt' else 'lean')
 run=json.loads((root/'Evidence/A/run.json').read_text(encoding='utf8'))
 check(run['status']=='PASS' and sha(lean)==run['lean_sha256'],'main run or compiler')
 def path(m):return Path(*m.split('.')).with_suffix('.lean')
 with tempfile.TemporaryDirectory(dir=a.work) as stage:
  d=a.built.resolve() if a.built else Path(stage).resolve()
  env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
  env.update(LEAN_PATH=str(d),LEAN_SRC_PATH=str(d),LEAN_NUM_THREADS='1')
  def invoke(*args):
   c=subprocess.run([lean,'-j1','-DwarningAsError=true',*args],cwd=d,env=env,capture_output=True)
   check(c.returncode==0 and not c.stderr and b'error:' not in c.stdout,(c.stderr+c.stdout)[-800:])
   return c.stdout.decode('utf8')
  for m in run['order']:
   f=path(m);obj=f.with_suffix('.olean')
   if not a.built:
    (d/f).parent.mkdir(exist_ok=True,parents=True)
    (d/f).write_bytes((root/'Lean'/f).read_bytes())
    check(sha(d/f)==run['inputs'][f.as_posix()],str(f))
    invoke('-o',obj.as_posix(),f.as_posix())
   check(sha(d/obj)==run['objects'][m],str(obj))
  trace=invoke('--run',str(root/'Checks'/'Trace.lean'),'Main')
 nodes={};edges=[]
 for line in trace.splitlines():
  tag,*v=line.split('\t')
  if tag=='N':nodes[v[0]]=set()
  elif tag=='E':edges.append(v)
  else:raise RuntimeError(line)
 for n,m in edges:check(m in nodes,m);nodes[n].add(m)
 inv=(root/'Evidence/A/inventory.tsv').read_text().splitlines()[1:]
 check(set(nodes)=={l.split('\t')[1] for l in inv},'all declarations')
 def closure(n):
  todo=[n];seen=set()
  while todo:
   x=todo.pop()
   if x in seen:continue
   seen.add(x);todo.extend(nodes[x])
  return seen
 targets={}
 for n in ['T1.main','Twin.certify','Twin.ToFew.family','Twin.ToSharp.family','FewCost.old_exact','FewCost.new_exact','Rank.four','Rank.seven']:
  roots=closure(n)
  targets[n]=dict(count=len(roots),named=sorted(roots.intersection({
    'Ports.bridge','Ports.sync','Ports.shifted_cut','Height13.Sharp.align',
    'BinaryCut.transfer','BinaryCut.dichotomy','Counter.outcome','Counter.words',
    'Twin.outcome','Twin.long_ok','Counter.Inverse.lower','Twin.Inverse.lower',
    'Rank.stabilize','FewCost.reverse_prefix','FewCost.budget','FewCost.full_budget'})))
 for n in ['T1.main','Twin.certify','Twin.ToFew.family','Twin.ToSharp.family']:
  r=closure(n)
  check({'Ports.bridge','BinaryCut.transfer','Twin.outcome','Counter.words'}<=r,n)
  check(not r.intersection({'Ports.sync','Height13.Sharp.align','Counter.outcome'}),n)
 check('Counter.Inverse.lower' in closure('FewCost.old_exact'),'old certificate')
 check('Twin.Inverse.lower' in closure('FewCost.new_exact'),'new certificate')
 check(all('Rank.stabilize' in closure(n) for n in ('Rank.four','Rank.seven')),'rank')
 data=dict(nodes=len(nodes),edges=len(edges),targets=targets,dependencies={k:sorted(v) for k,v in sorted(nodes.items())})
 payload=(json.dumps(data,ensure_ascii=False,indent=1)+'\n').encode()
 if a.save:a.save.write_bytes(payload)
 else:check(payload==(root/'Evidence/graph.json').read_bytes(),'graph drift')
 print('PASS',len(nodes),len(edges),hashlib.sha256(payload).hexdigest())
if __name__=='__main__':main()
