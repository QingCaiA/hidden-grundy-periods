"""Generate finite rank/partner certificates or the uncovered moves.
For a positive candidate q, try both column orders. The general implication
is proved in Rank.seven and Rank.four. No proof of nonperiodicity from failure.
"""
import argparse,json
from check import families,enc,source,old,check,sg,rot
def profile(S,z):
 if z==4:
  core={2,5,6,8,11};D={2,5,6,7,8,11};A=[5,12]
  check(core<=S and 7 not in S,'Z4 base or short 7')
 elif z==7:
  D={2,3,4,5,8,9,10,11};A=[6,8,10,12]
  check({2,3,5,8}<=S and bool(S&{10,11}),'Z7 base')
 else:raise ValueError('Choose z=4 or 7')
 check(min(S)>0 and {s%13 for s in S}<=D,'forbidden residues')
 return A
def cert(S,z,q):
 S=set(S);A=profile(S,z)
 check(q>0 and q%13==0,'q must be a positive multiple of 13')
 records=[]
 for rev in (False,True):
  R=[(13-x if rev else x) if x in A else 0 for x in range(13)]
  steps=[]
  for s in sorted(S):
   edge=[(x,(x+s)%13) for x in A if (x+s)%13 in A]
   if not edge:steps.append([s,'no active pair']);continue
   if all(R[x]<R[y] for x,y in edge):steps.append([s,'rank']);continue
   if abs(q-s) in S:steps.append([s,'pair',abs(q-s)])
   else:steps.append([s,'uncovered'])
  bad=[r[0] for r in steps if r[1]=='uncovered']
  records.append(dict(rank=R,uncovered=bad,steps=steps))
 return dict(q=q,z=z,tail_proved=any(not r['uncovered'] for r in records),orders=records)
def candidates(S,z):
 S=set(S);A=profile(S,z)
 # A nonvacuous mirror has q=s+t or q=s-t. Include the empty-side fallback.
 Q={13}|{q for s in S for t in S for q in (s+t,s-t) if q>0 and q%13==0}
 good=[]; best=None;score=None
 for q in sorted(Q):
  a=cert(S,z,q)
  if a['tail_proved']:good.append(q)
  h=min(len(r['uncovered']) for r in a['orders'])
  if score is None or h<score:score=h;best=a
 return dict(moves=sorted(S),candidates=len(Q),proven=good,best=best)
def controls():
 data={}
 for tag,S,z,q in [('six7',[2,3,5,8,11,17],7,13),('seven4',[2,5,6,8,11,20,28],4,26),
        ('six7_uncovered',[2,3,5,8,10,9],7,26),
        ('short4',[2,3,4,5,8,11],7,13),
        ('seven7_q26_fails_q39_passes',[2,3,5,8,10,17,22],7,26)]:
  data[tag]=dict(at=cert(S,z,q),search=candidates(S,z))
 for k in families:
  data[k]=candidates(enc(k,source(2)),families[k][3])
 data['predecessor']=candidates(enc('Few',old+[264]),7)
 check(data['six7']['at']['tail_proved'] and data['seven4']['at']['tail_proved'],'positive controls')
 check(not data['six7_uncovered']['at']['tail_proved'],'missing proof')
 check(all(not data[k]['proven'] for k in families),'oversized period')
 edits=[]
 for desc,T in [('old',old+[264]),('new',source(2)),('short',[1]),('other',[1,3,4,9])]:
  S=set(enc('Few',T));q=91
  check(cert(S,7,q)['orders'][0]['uncovered']==[48],desc)
  for tag,V in [('remove48',S-{48}),('insert43',S|{43})]:
   c=cert(V,7,q)
   check(c['tail_proved'],desc)
   m=max(V);g=sg(sorted(V),3*m+2*q)
   cut=1+max((i for i in range(len(g)-q) if g[i]!=g[i+q]),default=-1)
   check(cut+m+q<=len(g),('extend run',desc))
   edits.append(dict(source=desc,edit=tag,count=len(V),M=m,start=cut,
       period=rot(g[cut:cut+q]),order=c['orders'][0]))
 data['edits']=edits
 return data
if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--z',type=int,choices=[4,7]);ap.add_argument('--q',type=int)
 ap.add_argument('--moves',type=int,nargs='+');ap.add_argument('--out')
 args=ap.parse_args()
 if args.moves:
  result=cert(args.moves,args.z,args.q) if args.q else candidates(args.moves,args.z)
 else:result=controls()
 text=json.dumps(result,indent=1)+'\n'
 if args.out:
  with open(args.out,'w',encoding='utf8',newline='\n') as f:f.write(text)
 else:print(text,end='')
