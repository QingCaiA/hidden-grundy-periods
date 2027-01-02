"""Fresh build, independent kernel replay and leanchecker --fresh."""
from pathlib import Path
import subprocess,os,sys,shutil,re,hashlib,json,argparse
import tempfile
out=Path(__file__).resolve().parent
temp=tempfile.TemporaryDirectory()
stage=Path(temp.name)
bin_dir=Path(sys.argv[1]).resolve()
suffix=".exe" if os.name=="nt" else ""
lean=bin_dir/("lean"+suffix)
checker=bin_dir/("leanchecker"+suffix)
env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
env.update(LEAN_PATH=str(stage),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+os.pathsep+env['PATH'],TEMP=str(stage),TMP=str(stage))
def ok(cond,reason):
    if not cond:raise RuntimeError(str(reason))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(*cmd):
    r=subprocess.run(cmd,cwd=stage,env=env,capture_output=True,encoding='utf8')
    ok(not r.returncode and not r.stderr and not re.search(r'warning:|error:|sorryAx|PANIC|uncaught exception',r.stdout),(cmd,r.stderr,r.stdout[-1300:]))
    return r.stdout
ver=run(lean,'--version').strip()
ok('4.36.0,' in ver and '611c117bfaf7' in ver,ver)
replay=out/'Replay.lean'
opts=[lean,'-j1','-DwarningAsError=true']
inputs={};names=[]
def build(n):
    if n in inputs:return
    p=Path(n.replace('.','/')+'.lean')
    local=n in ['FourRoute', 'FourWindow', 'FourResult', 'NineSides', 'UniversalNine']
    src=out/p
    data=src.read_text(encoding='utf-8-sig')
    ok(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|opaque|partial|native_decide|ofReduce\w*|implemented_by|extern|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler|debug_skipKernelTC)\b',data),n)
    deps=re.findall(r'(?m)^import (\S+)',data)
    for m in deps:
        if m not in ['Init','Std']:build(m)
    dest=stage/p
    obj=p.with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dest)
    print(n,flush=True)
    ok(not run(*opts,'-o',obj,p),n)
    ok(digest(src)==digest(dest),'changed source')
    inputs[n]=dict(source=digest(src),object=digest(stage/obj),imports=deps,new=local)
    if local:names.extend([('PhaseCount.PairGame.' if n=='FourRoute' else 'PhaseCount.')+x for x in re.findall(r'(?m)^theorem (\w+)',data)])
entry='UniversalNine'
build(entry)
source='import '+entry+'\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in names)
(stage/'Signatures.lean').write_text(source,encoding='utf8')
sign=run(*opts,'Signatures.lean')
ok(all("'"+n+"' " in sign for n in names),sign)
log=run(*opts,'--run',replay,entry,*inputs)
(stage/'actual-replay.log').write_text(log,encoding='utf8')
slots=re.findall(r'^AX (\S+) (\S+) #?\[([^\]]*)\]$',log,re.M)
checks=re.findall(r'^REPLAY (.+)$',log,re.M)
ok(len(checks)==len(set(checks))==len(slots) and set(checks)=={n for _,n,_ in slots},'inventory')
ok({m for m,n,a in slots}==set(inputs) and set(names)<=set(checks),'module and entry list')
ax={x.strip() for m,n,a in slots for x in a.split(',') if x.strip()}
ok(ax<={'propext','Classical.choice','Quot.sound'} and log.strip().endswith(f'PASS modules={len(inputs)} entries={len(checks)} replayed={len(checks)}'),('proof',ax,log[-200:]))
edges={}
for a,b in re.findall(r'^EDGE (\S+) (\S+)$',log,re.M):edges.setdefault(a,set()).add(b)
def closure(n):
    todo=[n];seen=set()
    while todo:
        n=todo.pop()
        if n not in seen:seen.add(n);todo.extend(edges.get(n,[]))
    return seen
required={'PhaseCount.exponentCut':'PhaseCount.smallExponent PhaseCount.sevenExponent',
          'PhaseCount.smallExponent':'PhaseCount.scarce PhaseCount.fourExponent',
          'PhaseCount.fourExponent':'PhaseCount.fourBound PhaseCount.stateBound PhaseCount.rowCode PhaseCount.repeatCode PhaseCount.packRead PhaseCount.PairGame.nextNo PhaseCount.PairGame.cap PhaseCount.PairGame.twoValues PhaseCount.rowValid PhaseCount.profile PhaseCount.savings',
          'PhaseCount.frontTwo':'PhaseCount.fourExponent PhaseCount.fourBound',
          'PhaseCount.backTwo':'PhaseCount.fourExponent PhaseCount.fourBound',
          'PhaseCount.exact':'PhaseCount.cycleMod PhaseCount.mergeTail PhaseCount.lower PhaseCount.phase',
          'PhaseCount.sevenExponent':'PhaseCount.nineSeven PhaseCount.sevenState PhaseCount.rowRead PhaseCount.packRead PhaseCount.agree PhaseCount.heightBound PureGame.boundary13_iff Delay.palette Delay.test7'}
for k,n in required.items():ok(set(n.split())<=closure(k),(k,set(n.split())-closure(k)))
print('Replay',log.strip().splitlines()[-1],flush=True)
fresh=run(checker,'--fresh','--verbose',entry)
ok('replaying '+entry+' with --fresh' in fresh,fresh[-500:])
print(sign)
print("Official fresh replay passed.", sorted(ax))
temp.cleanup()
