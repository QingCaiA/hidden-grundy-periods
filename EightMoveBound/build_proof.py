"""Build the bundled Lean proof using only the Lean standard library."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

source = Path(__file__).resolve().parent / 'proof'
targets = ('NineResult', 'Collision9')
claims = ('Ninth.pointwise', 'Ninth.strict', 'Ninth.attained', 'Cls.nine',
          'EightCheck.z7Bounds', 'Ninth.exactNine', 'Ninth.Five.family',
          'Ninth.Five.noParent', 'StripGap.middle')

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean', default='lean', help='Lean 4.36.0 executable')
    cli.add_argument('-j', type=int, default=1, help='concurrent module builds')
    cli.add_argument('--fresh', action='store_true', help='also run leanchecker --fresh')
    args = cli.parse_args()
    exe = shutil.which(args.lean)
    if not exe or args.j < 1:
        cli.error('provide a Lean executable and a positive number of jobs')
    version = subprocess.check_output([exe, '--version'], text=True)
    if 'version 4.36.0,' not in version:
        raise RuntimeError('expected Lean 4.36.0, got ' + version)
    print(version.strip(), flush=True)
    files = {'.'.join(f.relative_to(source).with_suffix('').parts): f.relative_to(source)
             for f in source.rglob('*.lean')}
    graph = {}
    for mod, name in files.items():
        code = (source/name).read_text('utf-8-sig')
        graph[mod] = set(re.findall(r'^import\s+([\w.]+)',code,re.M)) - {'Init','Std'}
        if not graph[mod] <= set(files):
            raise ValueError((mod, graph[mod] - set(files)))
    with tempfile.TemporaryDirectory(prefix='grundy-') as temp:
        work = Path(temp)
        env = {k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_', 'LAKE_'))}
        env.update(LEAN_PATH=str(work), LEAN_NUM_THREADS='1')
        def run(*cmd):
            subprocess.run(cmd, cwd=work, env=env, check=True)
        def build(mod):
            name = files[mod]
            (work/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(source/name, work/name)
            run(exe, '-j1','-DwarningAsError=true','-o',name.with_suffix('.olean'),name)
        done = set()
        pending = set(files)
        active = {}
        with cf.ThreadPoolExecutor(max_workers=args.j) as pool:
            while pending or active:
                for mod in sorted(pending):
                    if len(active) == args.j: break
                    if graph[mod] <= done:
                        pending.remove(mod)
                        active[pool.submit(build,mod)] = mod
                if not active: raise ValueError('cyclic imports')
                for job in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
                    job.result()
                    mod = active.pop(job)
                    done.add(mod)
                    print(f'{len(done)}/{len(files)} {mod}', flush=True)
        statements = [f'import {m}' for m in targets]
        for claim in claims:
            statements.extend((f'#check {claim}',f'#print axioms {claim}'))
        (work/'Audit.lean').write_text('\n'.join(statements)+'\n',encoding='utf8')
        run(exe, '-j1','-DwarningAsError=true','Audit.lean')
        if args.fresh:
            checker = Path(exe).with_name('leanchecker' + ('.exe' if os.name == 'nt' else ''))
            for target in targets:
                run(checker, '--fresh','--verbose',target)

if __name__ == '__main__':
    main()
