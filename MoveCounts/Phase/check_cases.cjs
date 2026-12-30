'use strict';
// Standalone calculation. The only game rule used to generate data is legal mex.
const assert=require('node:assert/strict');
const limit=+process.argv[2]||64, maxRows=16000;
const sg=Buffer.alloc(maxRows*13);
function moves(h,a,r,B) {
  return [2,3,5,8,h<5?10:11,13*a-4,13*r+(h<=2?2:4),
    13*B+[0,-4,-2,-4,-2,2,4][h]].sort((a,b)=>a-b);
}
function solve(S){
  const M=S[7], seen=new Map();
  assert(new Set(S).size===8 && S[0]===2);
  let top=0;
  for(let i=0;i<maxRows;i++){
    for(let j=0;j<13;j++){
      const n=13*i+j;
      let mask=0;
      for(let k=0;k<8&&S[k]<=n;k++)mask|=1<<sg[n-S[k]];
      const v=31-Math.clz32((mask+1)&~mask);
      assert.equal(v===0,j===0||j===1||j===7);
      sg[n]=v;
      if(v>top)top=v;
    }
    const n=13*(i+1);
    if(n<M)continue;
    const state=sg.toString('latin1',n-M,n);
    const old=seen.get(state);
    if(old===undefined){seen.set(state,n);continue;}
    const p=n-old;
    let mu=old-M;
    while(mu>0&&sg[mu-1]===sg[mu-1+p])mu--;
    // Test the shortest shift of the circular block. A complete M-window
    // gives a tail. A smaller period must also rotate this particular block.
    const cycle=sg.toString('latin1',mu,mu+p);
    assert.equal((cycle+cycle).indexOf(cycle,1),p);
    assert(mu===0||sg[mu-1]!==sg[mu-1+p]);
    return {M,p,mu,top,n};
  }
  return null;
}
function before(h,a,r,B,S){
  if(h>4)return true;
  const target=(j,t)=>Math.floor(j/a)%2===t?j:j%a===0?Infinity:j+a-j%a;
  const z=target(r,+(h<=2))<target(B,+(h%2===0));
  return z&&(h<=2||!S.includes(Math.abs(13*a-4+Sstep(h,r)-(13*B-(h%2===0?2:4)))));
}
function Sstep(h,r){return 13*r+(h<3?2:4)}
function check(h,a,r,B,stat){
  const S=moves(h,a,r,B);
  const eligible=before(h,a,r,B,S);
  const z=solve(S);
  stat.all++;
  if(eligible)stat.pre++;
  if(!z){stat.unresolved++;return;}
  const {M,p,mu,top,n}=z;
  stat.heaps+=n;
  if(mu===0)stat.pure++;
  if(h===6)assert(mu>0);
  if(h<=4 && eligible && mu===0){
    const X=i=>sg[13*i+6], Z=i=>sg[13*i+10], W=i=>sg[13*i+12];
    const L=a+r;
    if(h<=2){
      const band=Array.from({length:a},(_,d)=>B-a+d);
      for(let i=0;i<B;i++){
        const k=i%L, m=(i%(2*L)>=L), bit= Math.floor(k/a)%2;
        assert.equal(X(i),3+(bit^m));
        assert.equal(Z(i),3+((k<r?bit:0)^m));
      }
      if(h===1){
        assert(r>a||B===a+r);
        assert(B%(2*L)!==a);
        assert(band.every(i=>X(i)===3||Z(i)===3));
      }else{
        assert(band.every(i=>(X(i)!==3||Z(i)===4)&&(i+r<B||Z(i)!==3||W(i+r-B)===3)));
        if(r<=a||band.every(i=>X(i)===4))assert.equal(13*(B+r)%p,0);
        else {const d=2*L-B%(2*L);assert(d>0&&d<a);}
      }
    }
  }
  if(mu===0){
    if(h===3)assert.equal(13*(B+r)%p,0);
    if(h===4)assert.equal(13*(B+a+r)%p,0);
    if(h===5){
      const v=B%(a+r+1);
      for(let d=1;d<Math.min(r,B);d++)assert(sg[13*(B-d)+8]!==4||sg[13*(B-d-1)+10]!==3);
      if(a>=2&&r>=2&&B>=2)assert(a+r<=B+1||2*r<=B);
      if(r<a && r>=2)assert(v<=1||v>=2*r);
      if(B+1===a+r||r<a&&v===a+r-1)assert.equal(13*(B+1)%p,0);
    }
  }
  if(eligible){
    stat.prePure+=+(mu===0);
    if(mu===0&&p>3*M)stat.over3++;
    if(mu===0&&(!stat.record||p*stat.record.M>M*stat.record.p))stat.record={a,r,B,M,p,mu,top};
    if(mu===0 && h===1 && B!==a+r)stat.unaligned++;
    if(mu===0 && h===2 && p!==13*(B+r))stat.otherPeriod++;
    if(mu===0 && h===5 && p!==13*(B+1)&&p!==13*(a+r+B+1))stat.otherPeriod++;
    if(mu===0 && h===5 && (p===13*(B+1)||p===13*(a+r+B+1)))
      stat[p===13*(B+1)?'near':'sum']++;
    if(h===2&&r>a&&B%(2*(a+r))>2*(a+r)-a)stat.narrow++;
  }
  return {row:h,a,r,B,S,eligible,...z};
}
function init(row){
 const s={row,all:0,pure:0,pre:0,prePure:0,over3:0,unresolved:0,heaps:0,record:null};
 if(row===1)s.unaligned=0;
 if(row===2){s.otherPeriod=0;s.narrow=0;}
 if(row===5){s.otherPeriod=0;s.near=0;s.sum=0;}
 return s;
}
const table=[];
for(let h=1;h<=6;h++){
 const s=init(h);
 for(let a=1;a<=limit;a++)for(let r=1;r<=limit;r++)for(let B=h<=4?a+1:h===5?1:r+1;B<=limit;B++)check(h,a,r,B,s);
 table.push(s);
}
const extra=[[1,1,1,2],[1,1,3,3],[2,1,1,2],[2,2,6,15],[2,1,3,2],[3,1,2,7],[4,1,2,2],[4,1,2,6],[5,2,2,1],[5,3,4,11],[5,5,3,16],[6,1,1,2],[6,3,2,7]].map(v=>check(...v,init(v[0])));
console.log(JSON.stringify({limit,maxRows,node:process.version,table,extra},null,2));
