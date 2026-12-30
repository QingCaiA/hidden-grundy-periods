"""Rebuild the independent Gate entry from copied sources in a fresh directory."""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path
here=Path(__file__).resolve().parent
lean=here.parent/'Lean'
sys.path.insert(0,str(lean))
from check_replay import named,require,ALLOW
mods='Rules Template PureGame.Basic Ports Block Four Few BinaryCut Rank Columns Gate'.split()
def path(m):return Path(*m.split('.')).with_suffix('.lean')
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
 ap=argparse.ArgumentParser()
 ap.add_argument('--bin',type=Path,required=True)
 ap.add_argument('--work',type=Path)
 ap.add_argument('--logs',type=Path,required=True)
 args=ap.parse_args()
 logs=args.logs.resolve();logs.mkdir(parents=True)
 bin=args.bin.resolve(strict=True)
 exe=bin/('lean.exe' if os.name=='nt' else 'lean')
 chk=bin/('leanchecker.exe' if os.name=='nt' else 'leanchecker')
 src={path(m):(here if m=='Gate' else lean)/path(m) for m in mods}
 for f in ['Replay.lean','check_replay.py','lean-toolchain']:src[Path(f)]=lean/f
 rec=dict(order=mods,source={str(k):digest(v) for k,v in src.items()},objects={},
          verifier=digest(Path(__file__)),lean=digest(exe),checker=digest(chk),commands=[])
 with tempfile.TemporaryDirectory(dir=args.work,prefix='gate-') as stage:
  d=Path(stage).resolve()
  require(not list(d.iterdir()),'directory')
  for k,v in src.items():
   (d/k).parent.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(v,d/k)
   require(digest(d/k)==rec['source'][str(k)],str(k))
  env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
  env.update(LEAN_PATH=str(d),LEAN_SRC_PATH=str(d),LEAN_NUM_THREADS='1',PATH=str(bin)+os.pathsep+env['PATH'])
  prev=Path.cwd();os.chdir(d)
  def call(tag,prog,*args):
   p=subprocess.run([prog,*args],capture_output=True,stdin=subprocess.DEVNULL,env=env)
   record={'name':tag,'cmd':[Path(prog).name,*args],'exit':p.returncode,'stderr':len(p.stderr),'stdout':len(p.stdout)}
   rec['commands'].append(record)
   txt=p.stdout.decode('utf8').replace('\r\n','\n')
   if txt:(logs/(tag+'.txt')).write_bytes(txt.encode())
   if p.stderr:(logs/(tag+'.stderr')).write_bytes(p.stderr)
   print(tag,p.returncode,len(p.stderr),flush=True)
   require(p.returncode==0 and not p.stderr and not re.search('error:|warning:|sorryAx|uncaught exception',txt,re.I),tag)
   return txt
  try:
   require('version 4.36.0,' in call('version',exe,'--version'),'toolchain')
   for m in mods:
    f=path(m);obj=f.with_suffix('.olean')
    require(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|extern|implemented_by|ofReduceBool|ofReduceNat|trustCompiler|partial|opaque|elab|macro|run_cmd|run_tac|skipKernelTC)\b',f.read_text(encoding='utf8')),m)
    call(m,exe,'-j1','-DwarningAsError=true','-o',obj.as_posix(),f.as_posix())
    rec['objects'][m]=digest(obj)
   ns=[n for m in mods for _,p,n in named(m) if not p]
   require(len(set(ns))==len(ns) and 'Gate.obstruction' in ns and 'Gate.separates' in ns and 'Gate.main' in ns and 'Gate.exact' in ns,'coverage')
   a='import Gate\n#print Gate.drop48\n#print Gate.add43\n#print Gate.edited\n#print Gate.cutAt\n#print Gate.small\n#print Gate.read\n#print Gate.digits\n'+'\n'.join('#check '+n+'\n#print axioms '+n for n in ns)
   Path('Audit.lean').write_bytes((a+'\n').encode())
   txt=call('audit',exe,'-j1','-DwarningAsError=true','Audit.lean')
   rows=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",txt)
   require([n for n,_ in rows]==ns and {s.strip() for n,v in rows for s in v.split(',') if s.strip()}<=ALLOW,'axioms')
   txt=call('replay',sys.executable,'-B','-X','utf8','check_replay.py','Gate',*mods)
   rec['summary']=txt.strip().splitlines()[-1]
   require('internal stderr_bytes=0' in txt and 'replay exit 0' in txt and 'REPLAY PASS modules=11' in rec['summary'],'replay')
   shutil.copyfile('inventory.tsv',logs/'inventory.tsv')
   require('replaying Gate with --fresh' in call('fresh',chk,'--fresh','--verbose','Gate'),'fresh')
   require(all(digest(v)==digest(d/k)==rec['source'][str(k)] for k,v in src.items()),'source drift')
   require(all(digest(path(m).with_suffix('.olean'))==rec['objects'][m] for m in mods),'object drift')
   rec['status']='PASS'
   (logs/'run.json').write_bytes((json.dumps(rec,indent=2)+'\n').encode())
   print(rec['summary'])
  finally:os.chdir(prev)
if __name__=='__main__':run()
