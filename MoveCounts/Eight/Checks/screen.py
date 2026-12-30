"""Classify one exceptional 8-move table. Input exactly eight positive integers."""
from direct import classify7,solve
import argparse,json
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('S',nargs=8,type=int)
p.add_argument('--limit',type=int,default=5000)
opt=p.parse_args()
S=set(opt.S)
if len(S)!=8 or min(S)<1 or opt.limit<1:p.error('distinct positive steps and positive limit required')
F={s for s in S if s<13}
R={s%13 for s in S}
M=max(S)
if F=={2,5,6,8,11} and R<={2,5,6,7,8,11}:
    j=4
    bound=max(13,M+6,2*M-38)
    row='Z4'
elif {2,3,5,8}<=F<={2,3,5,8,9,10,11} and F&{10,11} and R<={2,3,4,5,8,9,10,11} and R&{4,9}:
    j=7
    row=classify7(S)
    bound=None if row else max(13,2*M+8)
else:
    print('Outside both exceptional branches. If outcomes have pure period 13, SG has period 13.')
    raise SystemExit
res=solve(S,j,opt.limit)
if res:res.pop('word')
print(json.dumps(dict(zero_residues=[0,1,j],row=row,upper_bound_if_pure=bound,
    exact=res,cutoff_reached=res is None),indent=2))

