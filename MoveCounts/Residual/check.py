"""Rebuild the exact imported Lean 4.36 closure and require two replay methods.
Use an empty destination. No pre-existing project objects are loaded.
"""
import argparse,hashlib,json,os,subprocess,shutil,re,sys,time
from pathlib import Path
def require(x,reason):
    if not x:raise ValueError(str(reason))
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def contains_bad_name_only(line,bad):
    # Exclude exactly seven qualified identifiers, only in the declaration
    # name slot of a verified AX/REPLAY record. Never replace the raw log.
    fields=line.split('\t')
    if (fields[0],len(fields)) not in {('AX',5),('REPLAY',3)}:return False
    if bad.search('\t'.join(fields[:2]+fields[3:])):return False
    return bool(re.fullmatch(r'PureGame\.Rigidity\.exception(?:\.eq_1)?|BinaryCut\.exception(?:\._proof_1_[1-4])?',fields[2]))

def verify(src,dest,atlas,bin_dir):
    sys.path.insert(0,str(atlas))
    from agentatlas.lean_audit import closure,file,BAD
    from agentatlas.audit_436 import parse,ALLOW
    engine=atlas/'agentatlas'
    exe=bin_dir/'lean.exe'
    checker=bin_dir/'leanchecker.exe'
    replay=engine/'Replay436.lean'
    standard=bin_dir.parent/'lib/lean'
    lock_files=[exe,checker,replay,engine/'lean_audit.py',engine/'audit_436.py',
                standard/'Std.olean',standard/'Init.olean',standard/'Lean.olean',standard/'Lean/Replay.olean']
    locks={f.name:sha(f) for f in lock_files}
    inputs=closure(src,'Joint')
    modules=list(inputs)
    requested=['Oct.SeedLift.diff','Oct.SeedLift.strip','Oct.SeedLift.forced','Oct.SeedLift.four',
               'Seven.eight','Twin.ToFew.feasible','Twin.ToFour.feasible',
               'Oct.fourSharp','Oct.family','Aligned8.liveStep','Aligned8.compare','Aligned8.copy12','Aligned8.rotate',
               'Aligned8.three','Aligned8.period','Aligned8.linear','Aligned8.prefixBound','Aligned8.smallImplies',
               'Aligned8.dividesCase','Aligned8.formula','Aligned8.sg_exists','Aligned8.outcome','Aligned8.family',
               'EightCheck.project','EightCheck.onlySeven','EightCheck.z4Bounds','EightCheck.z7Bounds','EightCheck.eightIff','EightCheck.residual']
    requested += ['ZSix.Field.close','ZSix.sumClose','ZSix.PlusTwo.firstWindow','ZSix.PlusTwo.width',
                  'ZSix.oddWidth','ZSix.firstCut','ZSix.second','ZSix.secondCut','ZSix.third','ZSix.fourth',
                  'ZSix.Mixed11.boundary','ZSix.Mixed11.strip','ZSix.Mixed11.aligned','ZSix.TwoFour.fit',
                  'ZSix.TwoFour.grid','ZSix.sixth','ZSix.residual','ZSix.main']
    requested += (src.parent/'Audit'/'entries.txt').read_text(encoding='utf8').split()
    dest.mkdir(parents=True,exist_ok=False)
    logs=dest/'logs';logs.mkdir()
    build=dest/'build';build.mkdir()
    record={'status':'INCOMPLETE','runner':sha(Path(__file__)),'method':'Independent joint audit, AgentAtlas 4.36 replay driver and parser, official fresh checker',
            'inputs':inputs,'tools':locks,'entry':'CutTwo','requested':requested,'objects':{},'steps':[]}
    def save():
        temp=dest/'progress.tmp'
        temp.write_text(json.dumps(record,ensure_ascii=False,indent=2),encoding='utf-8')
        temp.replace(dest/'independent.json')
    env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
    env.update(LEAN_PATH=str(build),LEAN_SRC_PATH=str(build),LEAN_NUM_THREADS='1',PATH=str(bin_dir)+os.pathsep+env['PATH'])
    def execute(stage,*cmd):
        t=time.monotonic()
        p=subprocess.run(cmd,env=env,cwd=build,timeout=1600,stdin=subprocess.DEVNULL,capture_output=True)
        info={'stage':stage,'cmd':[cmd[0].name,*cmd[1:]],'exit':p.returncode,'seconds':round(time.monotonic()-t,3)}
        for stream in ['stdout','stderr']:
            path=logs/(stage+'.'+stream)
            path.write_bytes(getattr(p,stream))
            info[stream]=sha(path)
        record['steps'].append(info)
        save()
        text=p.stdout.decode('utf8')
        require(p.returncode==0 and not p.stderr,(stage,p.returncode,p.stderr[-800:],text[-800:]))
        if stage=='replay':
            record['coverage']=parse(text,modules,requested)
            hits=[line for line in text.splitlines() if BAD.search(line)]
            require(all(contains_bad_name_only(x,BAD) for x in hits),hits)
            record['name_matches']=hits
        else:
            require(not BAD.search(text),(stage,text[-800:]))
        return text
    def check():
        require(all(sha(k)==locks[k.name] for k in lock_files),'tool changed')
        require(set(build.rglob('*.olean'))=={build/file(m,'.olean') for m in modules},'foreign object')
        for m in modules:
            require(sha(src/file(m))==sha(build/file(m))==inputs[m]['sha'],m)
            require(sha(build/file(m,'.olean'))==record['objects'][m],m)
    save()
    try:
        v=execute('version',exe,'--version').strip()
        require('version 4.36.0,' in v,v)
        record['distribution']=v
        opts=['-j1','-DwarningAsError=true']
        for i,m in enumerate(modules,1):
            f=file(m);o=file(m,'.olean')
            (build/f).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src/f,build/f)
            require(sha(build/f)==inputs[m]['sha'],m)
            require(not execute('build-'+str(i),exe,*opts,'-o',o.as_posix(),f.as_posix()).strip(),m)
            record['objects'][m]=sha(build/o)
        check()
        # Both phases are built from source in the same initially empty directory.
        if a.staged:
            for _ in range(3600):
                if (dest/'finalize').exists():break
                time.sleep(1)
            require((dest/'finalize').exists(),'missing final source signal')
        final=closure(src,'CutTwo')
        require(list(final)[:len(modules)]==modules and all(final[k]==inputs[k] for k in modules),'modified first stage')
        tail=list(final)[len(modules):]
        inputs.update(final)
        for m in tail:
            modules.append(m)
            f=file(m);o=file(m,'.olean')
            (build/f).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src/f,build/f)
            require(sha(build/f)==inputs[m]['sha'],m)
            require(not execute('build-'+str(len(modules)),exe,*opts,'-o',o.as_posix(),f.as_posix()).strip(),m)
            record['objects'][m]=sha(build/o)
        check()
        s='import CutTwo\n'+''.join(f'#check {t}\n#print axioms {t}\n' for t in requested)
        (build/'EntryAudit.lean').write_text(s,encoding='utf-8')
        declarations=execute('entries',exe,*opts,'EntryAudit.lean')
        matches=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",declarations)
        require([e for e,_ in matches]==requested,matches)
        record['axioms']={e:[x.strip() for x in a.split(',') if x.strip()] for e,a in matches}
        require(all(set(v)<=ALLOW for v in record['axioms'].values()),record['axioms'])
        require(record['axioms']['EightCheck.project']==[],'unexpected witness dependency')
        shutil.copyfile(replay,build/'AtlasReplay.lean')
        require(sha(build/'AtlasReplay.lean')==locks['Replay436.lean'],'replay module changed')
        execute('replay',exe,*opts,'--run','AtlasReplay.lean','CutTwo',*modules)
        fresh=execute('fresh',checker,'--fresh','--verbose','CutTwo')
        require('replaying CutTwo with --fresh' in fresh,fresh[-500:])
        check()
        record['status']='PASS'
        save()
        print(json.dumps({'status':record['status'],'coverage':record['coverage'],'steps':len(record['steps'])}))
    except BaseException as ex:
        record.update(status='FAILED',error=str(ex)[:1100])
        save()
        raise
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--src',type=Path,default=Path(__file__).resolve().parent/'Lean')
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--atlas',type=Path,default=Path(__file__).resolve().parent/'Audit')
    cli.add_argument('--bin',type=Path,required=True)
    cli.add_argument('--staged',action='store_true',help='Wait for a file named finalize in the audit directory before loading Joint and its remaining dependencies.')
    a=cli.parse_args()
    verify(a.src.resolve(strict=True),a.out.resolve(),a.atlas.resolve(strict=True),a.bin.resolve(strict=True))

