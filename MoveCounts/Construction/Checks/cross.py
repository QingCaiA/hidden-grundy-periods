"""Cross-check two Gate runs, table literals, public-review receipts and the direct tests."""
from pathlib import Path
import argparse,json,re,hashlib
from check import root,check,enc,sg
def read(f):return json.loads(f.read_text(encoding='utf8'))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--gate1',type=Path,default=root/'Evidence/Gate')
 ap.add_argument('--gate2',type=Path,default=root/'Evidence/GateB')
 ap.add_argument('--save',type=Path)
 args=ap.parse_args()
 a,b=args.gate1,args.gate2
 runs=[read(p/'run.json') for p in (a,b)]
 check(runs[0]==runs[1],'Gate run receipts')
 g=runs[0]
 check(g['status']=='PASS' and all(row['exit']==0 and row['stderr']==0 for row in g['commands']),'Gate commands')
 check(g['verifier']==sha(root/'Checks/verify_gate.py'),'verification code')
 for path,digest in g['source'].items():
  f=root/('Checks' if path=='Gate.lean' else 'Lean')/path.replace('\\','/')
  check(sha(f)==digest,str(f))
 matches={}
 for f in ('version.txt','audit.txt','replay.txt','inventory.tsv','fresh.txt'):
  check(sha(a/f)==sha(b/f),f)
  matches[f]=sha(a/f)
 data=read(root/'Evidence/direct.json')
 check(data['status']=='PASS' and data['logic']==1742,'direct computation')
 check(len(data['samples'])==16 and data['terms']==22014384,'coverage')
 src=(root/'Checks/Gate.lean').read_text(encoding='utf8')
 vals=re.findall(r'0x[0-9a-fA-F]+',src); check(len(vals)==2,'digit tables')
 edits=[]
 for mode,(val,S,k) in enumerate(zip(vals,[set(enc('Few',[1]))|{43},set(enc('Few',[1]))-{48}],[128,0])):
  word=sg(sorted(S),600)
  check(word[k:-91]==word[k+91:] and (not k or word[k-1]!=word[k+90]),'cut')
  check(int(val,16)==sum(z<<(4*j) for j,z in enumerate(word[:k+91])),'read')
  check(all(word[i]!=word[i+132] for i in range(k+91)),'safe')
  check(all((word[i]==0)==(i%13 in [0,1,7]) for i in range(len(word))),'outcome')
  edits.append(dict(op=['add43','drop48'][mode],cut=k,packed_length=k+91,period=91))
 out=dict(status='PASS',gate_objects=len(g['objects']),gate_commands=2*len(g['commands']),
          gate_replay=g['summary'],matches=matches,edits=edits)
 text=(json.dumps(out,indent=2)+'\n').encode()
 if args.save:args.save.write_bytes(text)
 else:check(read(root/'Evidence/cross.json')==out,'receipt drift')
 print(text.decode())
if __name__=='__main__':main()
