"""Local finite controls and independent prefix packing verifier. Python 3.11+.
Does not import Lean, use its candidate SG function or invoke a solver.
"""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json, re, argparse
root=Path(__file__).resolve().parents[1]
base=[1,6,7,8,9,11,16,17,22,26,30,31,32,37,42,43,44,45,49,52,56,57,58,103,125,127,128,129]
old=[1,2,6,7,8,9,15,23,28,33,37,42,50,51,63,71,73,75,79,82,87,104,110,117,118,119,130,133,137,141,169,186,191]
families={
'Few':(91,[2,3,5,8,11,17,48,74,80],[50],7,39,7,90,90,3417),
'Solo':(143,[2,3,5,8,10,24,28,35,48,108,119,243],[100],7,42,6,47,138,5391),
'Four':(104,[2,5,6,8,11,20,32,46,72,123,136,163,176],[59,19],4,73,6,90,77,3867),
'Sharp':(273,[2,5,6,8,11,45,46,72,111,201,267,279,345,396,462,474,540],[189,123],4,77,5,57,207,10224)}
def check(ok,why):
 if not ok:raise ValueError(why)
def source(n):return base+[134*n-63,134*n-37]
def enc(key,T):
 B,F,D,*_=families[key]
 S=sorted(F+[B*t-d for t in T for d in D])
 check(S[0]>0 and len(set(S))==len(S),('move',key,T))
 return S
def losses(S,H):
 a=bytearray()
 for i in range(H):a.append(not any(s<=i and a[i-s] for s in S))
 return bytes(a)
def sg(S,H):
 g=bytearray()
 for i in range(H):
  seen=set()
  for s in S:
   if s>i:break
   seen.add(g[i-s])
  v=0
  while v in seen:v+=1
  g.append(v)
 return bytes(g)
def rot(g):return (g+g).find(g,1)
def verify_pure(g,m,p):
 check(len(g)>=p+m and g[:m]==g[p:p+m] and rot(g[:p])==p,('pure',p,m))
 return sha256(g[:p]).hexdigest()
def onset(S,p,a):
 m=max(S);g=sg(sorted(S),a+p+m)
 check(g[a:a+m]==g[a+p:] and (not a or g[a-1]!=g[a+p-1]),('cut',a,p))
 check(rot(g[a:a+p])==p,('shorter',p))
 return {'k':len(S),'M':m,'p':p,'a':a,'mismatch':None if not a else [g[a-1],g[a+p-1]]}
def rowcheck():
 anchors={0,14,27,29,50,68,88,115}
 wires=[4,101,2,47,48,54,65]
 live=anchors|set(wires)
 check(all(any((i+j)%134 not in live for j in anchors) for i in range(1,134)),'anchors')
 count=0
 for p,r,x,y,has_prev in product((0,1),repeat=5):
  if (p and not r) or (not has_prev and (p,r,x,y)!=(1,1,0,0)):continue
  c=p|y
  row=anchors|{j for j,val in zip(wires,[p,r,1-x,x&(1-c),(1-x)&(1-c),x&c,x^c]) if val}
  prev=anchors|({101} if not p else set())|({54} if y else set()) if has_prev else set()
  poss=live-({101} if p else set())-({54} if not y else set()) if has_prev else set()
  for i in range(134):
   vals=set()
   for upper in (False,True):
    pr=poss if upper else prev
    hit=any((i-t in row) if i>=t else (134+i-t in pr) for t in base)
    for off in (63,37):
     w,j=divmod(i+off,134)
     port,v=(4,1-r) if w else (65,x)
     hit|=bool(v if j==port else upper and j in live)
    vals.add(hit)
   check(vals=={i not in row},('logic',p,r,x,y,has_prev,i))
   count+=1
 return count
def sourcecheck(n):
 a=source(n);P=134*n*2**n
 f=losses(a,P+max(a));h=verify_pure(f,max(a),P)
 for j in range(n*2**n):
  w,i=divmod(j,n);p=(i==0);r=(i+1<n)
  x=(w>>i)&1;c=(w%(1<<i)==(1<<i)-1)
  want={0,14,27,29,50,68,88,115}|{j for j,v in zip([4,101,2,47,48,54,65],[p,r,1-x,x and not c,not x and not c,x and c,x^c]) if v}
  check(want=={u for u,z in enumerate(f[134*j:134*j+134]) if z},('closed form',n,j))
 return dict(n=n,M=max(a),p=P,sha256=h)
def tree(path,S,H,K,m):
 src=path.read_text(encoding='utf8')
 bitmap=int(re.search(r'def bitmap : Nat := (0x[0-9A-Fa-f]+)',src)[1],16)
 f=losses(S,H);ls={i for i,v in enumerate(f) if v}
 check(sum(1<<i for i in ls)==bitmap,'prefix bitmap')
 forb={i-j for i in ls for j in ls if i>=j}
 opts={int(i):set(json.loads(a)) for i,a in re.findall(r'\| (\d+) => (\[[0-9, ]+\])',src)}
 for i,A in opts.items():
  check(i<H and i not in ls and {i-j for j in ls if j<i}-forb==A,('candidate list',i,H))
 check(any(min(v)>=m for v in opts.values()),'maximum')
 extra=re.search(r'def forcedRows : List Nat := (\[[\d, ]+\])',src)
 plan={tuple(json.loads(k)):(json.loads(extra[1]) if add else [])+json.loads(v)
       for k,add,v in re.findall(r'if chosen == (\[[\d, ]*\]) then (forcedRows \+\+ )?(\[[\d, ]+\]) else',src)}
 counts=[0,0,0]
 def rec(key):
  rows=plan[key];seen=set(key)
  counts[2]=max(counts[2],len(key))
  if len(rows)==1:
   counts[0]+=1;A=opts[rows[0]]
   check(bool(A) and seen.isdisjoint(A),'branch')
   for t in A:rec((t,)+key)
  else:
   counts[1]+=1
   for i in rows:
    check(opts[i] and seen.isdisjoint(opts[i]),('disjoint',key,i))
    seen.update(opts[i])
   check(len(key)+len(rows)>=K,'size')
 rec(())
 return dict(H=H,K=K,M=m,checked_rows=len(opts),branches=counts[0],leaves=counts[1],max_depth=counts[2])
def force(w):
 a,b=w
 safe=[t for t in range(1,91) if all(x!=y for x,y in zip(a,a[t:]))]
 forced={}
 for n,v in [(2,0),(4,0),(5,0),(8,0),(58,4),(23,3),(51,3),(58,3),(84,3),(90,3)]:
  good=[t for t in safe if t<=n and a[n-t]==v]
  check(v<a[n] and len(good)==1,'pin')
  forced[good[0]]=[n,v]
 check(set(forced)==set(families['Few'][1]+[41]),'pins')
 survivors=[];conflicts=[]
 for y,r in enumerate(w):
  for j,v in enumerate(r):
   if v!=5:continue
   x=next(((l,l+j-36) for l in range(37) if 0<=l+j-36<91 and b[l]==r[l+j-36]),None)
   if x is None:survivors.append([y,j])
   else:conflicts.append([y,j,*x])
 check(survivors==[[0,86],[1,84]],'alternatives')
 check(all((a[36],b[36])[i]==w[j][84] for i,j in ((0,1),(1,0))),'behind')
 return dict(pins=forced,survivors=survivors,conflicts=conflicts)
def controls():
 out=[]
 for k in (1,2,3,7,21):
  out.append(onset([2,3,5,8,10,13*k-4],26*k,0))
  out.append(onset([2,3,5,8,11,13*k-4],13,13*k+9))
  if k>=2:
   out.append(onset([2,5,6,8,11,13*k-6],13*k,0))
   out.append(onset([2,5,6,8,11,13*k-6,13*k+2],13*k,0))
 for k in (2,3):
  T=old+[192*k-120]
  out.append(onset([2,3,5,8,10]+[13*t-4 for t in T],13*192*k*2**k,9))
  out.append(onset(enc('Few',T),91*192*k*2**k,0))
 return out
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--out',type=Path);ap.add_argument('--through',type=int,default=5)
 ap.add_argument('--moves',nargs=2)
 a=ap.parse_args()
 if a.moves:
  key,n=a.moves;n=int(n);check(n>=2,'n');print(enc(key,source(n)));return
 data=dict(logic=rowcheck(),sources=[sourcecheck(i) for i in range(2,9)],
           new_tree=tree(root/'Lean/TwinInverse.lean',source(2),1140,30,231),
           old_tree=tree(root/'Lean/Counter/Data.lean',old+[264],2100,34,264),
           controls=controls(),tables={},samples=[])
 for key,(B,F,D,z,k,h,pk,e,delta) in families.items():
  t=sg(enc(key,[1]),2*B);w=[t[:B],t[B:]]
  check(max(j for j in range(B) if w[0][j]!=w[1][j])==e,'last')
  data['tables'][key]=[''.join(map(str,row)) for row in w]
  if key=='Few':data['inverse']=force(w)
  for n in range(2,a.through+1):
   T=source(n);S=enc(key,T);M=max(S);C=134*B;p=C*n*(2**n)
   check(len(S)==k and M==C*n-delta and 2**M<=p**C,'bounds')
   f=sg(S,p+M)
   sh=verify_pure(f,M,p)
   check(max(f)==h==f[pk],'height')
   word=bytes(int(i in [0,1,z]) for i in range(13))
   check(rot(word)==13 and bytes(int(x==0) for x in f)==(word*(len(f)//13+1))[:len(f)],'zeros')
   prediction=b''.join(w[1-i] for i in losses(T,len(f)//B+1))
   check(f==prediction[:len(f)],'substitution')
   data['samples'].append(dict(name=key,n=n,M=M,p=p,k=k,H=h,terms=len(f),sha256=sh,
                               moves=S if n==2 else None))
   print(key,n,k,M,p,h,flush=True)
 data['terms']=sum(x['terms'] for x in data['samples']);data['status']='PASS'
 if a.out:a.out.write_bytes((json.dumps(data,indent=2)+'\n').encode())
 print('PASS',data['terms'],data['old_tree'],data['new_tree'])
if __name__=='__main__':main()
