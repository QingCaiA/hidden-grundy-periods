"""Verify evidence against sources and check both independent audits.
This script checks logs. For a fresh kernel run use check.py.
"""
from pathlib import Path
import hashlib,json,sys,collections,re
from argparse import ArgumentParser
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'Audit'))
from agentatlas.lean_audit import closure,file,BAD
from agentatlas.audit_436 import parse,ALLOW
from check import contains_bad_name_only
def req(test,why):
    if not test:raise ValueError(why)
def sha(data):return hashlib.sha256(data).hexdigest()
def read(p):return json.loads(p.read_text(encoding='utf8'))
def main():
    opt=ArgumentParser()
    opt.add_argument('--first',type=Path,default=base/'Evidence'/'round1')
    opt.add_argument('--second',type=Path,default=base/'Evidence'/'round2')
    o=opt.parse_args()
    ins=closure(base/'Lean','Joint')
    ln=read(base/'Evidence'/'lineage.json')
    req(len(ins)==len(list((base/'Lean').rglob('*.lean')))==94,'closure')
    req(set(ln['sameSource'])|set(ln['newModules'])==set(ins),'sources')
    records=[]
    for k,folder in enumerate([o.first,o.second],1):
        d=read(folder/'independent.json')
        req(d['inputs']==ins and d['status']=='PASS' and d['entry']=='Joint','record')
        req(d['runner']==sha((base/'check.py').read_bytes()),'runner')
        req(d['tools']['Replay436.lean']==sha((base/'Audit/agentatlas/Replay436.lean').read_bytes()),'driver')
        req(d['tools']['audit_436.py']==sha((base/'Audit/agentatlas/audit_436.py').read_bytes()),'parser')
        req(set(d['objects'])==set(ins),'modules')
        req(len(d['steps'])==len(ins)+4,'command count')
        for s in d['steps']:
            req(s['exit']==0,s['stage'])
            for stream in ['stdout','stderr']:
                p=folder/'logs'/(s['stage']+'.'+stream)
                data=p.read_bytes() if p.exists() else b''
                req(sha(data)==s[stream],p)
                if stream=='stderr':req(not data,p)
                if stream=='stdout' and s['stage'].startswith('build-'):req(not data,p)
        replay=(folder/'logs'/'replay.stdout').read_text(encoding='utf8')
        req(all(contains_bad_name_only(x,BAD) for x in replay.splitlines() if BAD.search(x)),'diag')
        req(parse(replay,list(ins),d['requested']+ln['localTheorems'])==d['coverage'],'coverage')
        req('replaying Joint with --fresh' in (folder/'logs'/'fresh.stdout').read_text(encoding='utf8'),'fresh')
        req(all(set(x)<=ALLOW for x in d['axioms'].values()),'axioms')
        u=ln['checkedSignatures'][k-1]
        p=base/'Evidence'/f'signatures{k}.stdout'
        req(sha((base/'Audit/Signatures.lean').read_bytes())==u['source'] and u['exit']==0 and u['stdout']==sha(p.read_bytes()),'signatures')
        matches=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",p.read_text(encoding='utf8'))
        req([n for n,_ in matches]==ln['localTheorems'] and all({x.strip() for x in a.split(',') if x.strip()}<=ALLOW for _,a in matches),'signature audit')
        records.append(d)
    d,e=records
    for key in ('objects','inputs','tools','requested','axioms','coverage','runner'):
        req(d[key]==e[key],key)
    req([{a:v for a,v in x.items() if a!='seconds'} for x in d['steps']]==[{a:v for a,v in x.items() if a!='seconds'} for x in e['steps']],'different command evidence')
    req(ln['checkedSignatures'][0]['stdout']==ln['checkedSignatures'][1]['stdout'],'new entries')
    t=read(base/'Evidence'/'cases64.json')['table']
    req(all(s['unresolved']==0 for s in t),'case limit')
    print(json.dumps({'audit':'PASS','coverage':d['coverage'],'matching_objects':len(d['objects']),
      'matching_steps':len(d['steps']),'extra_signatures':len(ln['localTheorems']),
      'independent_cases':{key:sum(row[key] for row in t) for key in ('all','pure','pre','prePure','over3','heaps')}},
      indent=2))
if __name__=='__main__':main()
