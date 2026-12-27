"""Standalone replays of the two original source packages; no artifacts reused."""
import os,sys,tempfile,subprocess,shutil,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
work=Path(sys.argv[1]).resolve()
work.mkdir(parents=True,exist_ok=True)
logs=work/'logs'
logs.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_NUM_THREADS="1")
for label,d,top in [('R16','PureGame','PureGame'),('R35','Counter','Counter.Extension')]:
    tmp=Path(tempfile.mkdtemp(dir=work,prefix=label+'-'))
    arch=root/'Archive'/label
    shutil.copytree(root/d,tmp/d,ignore=shutil.ignore_patterns('*.olean*','*.ilean','*.ir'))
    if label=='R35':
        (tmp/'PureGame').mkdir()
        shutil.copyfile(arch/'Basic.lean',tmp/'PureGame'/'Basic.lean')
    else: shutil.copyfile(root/'PureGame.lean',tmp/'PureGame.lean')
    for f in ['lean-toolchain','Audit.lean','verify.mjs']: shutil.copyfile(arch/f,tmp/f)
    # Restrict the original R16 invocation to -j1 as well. No other edits.
    if label=='R16':
        path=tmp/'verify.mjs'
        s=path.read_text(encoding='utf8')
        if s.count("run('lean','-DwarningAsError=true'")!=2: raise RuntimeError(label)
        path.write_bytes(s.replace("run('lean','-DwarningAsError=true'", "run('lean','-j1','-DwarningAsError=true'").encode())
    with (logs/(label+'.log')).open('wb') as log:
        log.write(('Archive verifier SHA256 '+hashlib.sha256((arch/'verify.mjs').read_bytes()).hexdigest()+'\n').encode())
        log.flush()
        print('running',label,tmp,flush=True)
        subprocess.run(['node','verify.mjs'],cwd=tmp,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    s=(logs/(label+'.log')).read_text(encoding='utf8')
    if 'PASS | 14 modules' not in s or 'replaying '+top+' with --fresh' not in s: raise RuntimeError(label)
    print('PASS',label,flush=True)
