"""Replay the two supplementary modules over exactly the main 106-module build.
Usage: python -B check_extra.py --bin <lean-bin> --main <check.py directory> --out <new directory>
"""
from pathlib import Path
import sys,json,os,subprocess,shutil,hashlib,argparse,re
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'Audit'))
from agentatlas.lean_audit import closure,file,BAD
from agentatlas.audit_436 import parse,ALLOW
from agentatlas.store import require
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 cli=argparse.ArgumentParser()
 for name in ['bin','main','out']:cli.add_argument('--'+name,type=Path,required=True)
 args=cli.parse_args()
 home=args.main.resolve(strict=True)
 rec=json.loads((home/'independent.json').read_text(encoding='utf-8'))
 out=args.out.resolve()
 bindir=args.bin.resolve(strict=True)
 exe=bindir/'lean.exe'
 require(sha(exe)==rec['tools']['lean.exe'],'different lean binary')
 root=here/'Lean'
 files=closure(root,'FiveLast')
 base=closure(root,'CutTwo')
 require(rec['inputs']==base and set(rec['objects'])==set(base),'main closure or object set mismatch')
 require(set(files)-set(base)=={'FiveBounds','FiveLast'},'unexpected addition')
 out.mkdir(parents=True,exist_ok=False)
 build=out/'build';build.mkdir()
 for m in base:
  obj=file(m,'.olean');(build/obj).parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(home/'build'/obj,build/obj)
  require(sha(build/obj)==rec['objects'][m],m)
 env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
 env.update(LEAN_PATH=str(build),LEAN_SRC_PATH=str(build),LEAN_NUM_THREADS='1',PATH=str(bindir)+os.pathsep+env['PATH'])
 audit={'base':'CutTwo','base_objects':rec['objects'],'extra':{k:v for k,v in files.items() if k not in base},'objects':{},'runs':[],'driver':sha(Path(__file__))}
 def run(label,*params):
  cmd=[exe,'-j1','-DwarningAsError=true',*params]
  r=subprocess.run(cmd,cwd=build,env=env,stdin=subprocess.DEVNULL,capture_output=True,timeout=1400)
  name=out/(label+'.stdout')
  name.write_bytes(r.stdout)
  s=r.stdout.decode('utf-8')
  require(r.returncode==0 and not r.stderr and not BAD.search(s),(label,r.returncode,r.stderr[-700:],s[-700:]))
  audit['runs'].append(dict(label=label,cmd=['lean',*cmd[1:]],code=r.returncode,stdout=sha(name)))
  return s
 for m in audit['extra']:
  f=file(m);o=file(m,'.olean')
  shutil.copyfile(root/f,build/f)
  require(sha(build/f)==files[m]['sha'],m)
  require(not run(m,'-o',o.as_posix(),f.as_posix()).strip(),m)
  audit['objects'][m]=sha(build/o)
 names=['Residual.onlyFive','Residual.secondExact','Residual.test','Residual.lower',
        'Residual.Narrow.impossible','FirstMask.prior','FirstMask.locate','FirstMask.Long.repeatYZ',
        'FirstMask.Long.impossible','FirstMask.exactOne','FirstMask.noOne',
        'T1Cert.window','T1Cert.origin','T1Cert.certify','FifthMask.mark','FifthMask.bound',
        'FifthMask.exactOf','FifthMask.shortSpec','FifthMask.longSpec','FifthMask.shortIff',
        'FifthMask.block','FifthMask.gap','FifthMask.cut','FifthMask.main']
 (build/'EndCheck.lean').write_text('import FiveLast\n'+''.join(f'#check {x}\n#print axioms {x}\n' for x in names),encoding='utf-8')
 details=run('entries','EndCheck.lean')
 pairs=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",details)
 require([k for k,v in pairs]==names,'signature list')
 audit['axioms']={k:[x.strip() for x in v.split(',') if x.strip()] for k,v in pairs}
 require(all(set(v)<=ALLOW for v in audit['axioms'].values()),'axioms')
 driver=here/'Audit/agentatlas/Replay436.lean'
 require(sha(driver)==rec['tools'][driver.name],'replay program mismatch')
 text=driver.read_text(encoding='utf-8')
 key='#[{module := `Init}, {module := `Std}]'
 require(text.count(key)==1,'missing base')
 replay=build/'ExtraReplay.lean'
 replay.write_text(text.replace(key,'#[{module := `CutTwo}]'),encoding='utf-8')
 audit['modified_replay']=sha(replay)
 log=run('replay','--run','ExtraReplay.lean','FiveLast','FiveBounds','FiveLast')
 audit['coverage']=parse(log,list(audit['extra']),[x for x in names if x.startswith('FifthMask.')])
 for m,k in (rec['objects']|audit['objects']).items():
  require(sha(build/file(m,'.olean'))==k,m)
 require(files==closure(root,'FiveLast'),'source changed')
 audit['status']='PASS'
 (out/'extra.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2),encoding='utf-8')
 print(audit['coverage'])
if __name__=='__main__':main()

