'use strict';
// Independent, unseeded legal-move mex. No compact recurrence or phase table is used to play.
const assert=require('node:assert/strict');
const size=Number(process.argv[2] || 40);
assert(Number.isInteger(size) && 1<=size && size<=150);
let g=Buffer.alloc(131072);
const steps=(row,a,r,b)=>[2,3,5,8,row===5?11:10,13*a-4,13*r+(row<3?2:4),13*b+[0,-4,-2,-4,-2,2][row]].sort((x,y)=>x-y);
function lead(a,r,b,row){
  function trigger(i,v){for(let j=i;j<i+a;j++)if(3+(Math.floor(j/a)%2)===v)return j;return Infinity}
  return r%(2*a)!==0 && trigger(r,4)<trigger(b,row===1?3:4);
}
function bad(N,M,q){for(let i=N;i<N+M;i++)if(g[i]!==g[i+q])return i;return null}
function play(S,need,z7=true){
 const M=S.at(-1); let n=0,stop=Math.max(need,4*M+256);
 assert(S[0]>0&&new Set(S).size===S.length);
 for(;;){
  if(stop>g.length){const h=Buffer.alloc(2*stop);g.copy(h);g=h}
  while(n<stop){
   let mask=0;
   for(const s of S){if(s>n)break;mask|=1<<g[n-s]}
   let v=0;while(mask&(1<<v))v++;
   if(z7&&((v===0)!==[0,1,7].includes(n%13)))throw Error('Z7 mismatch');
   g[n++]=v;
  }
  // Closest previous full M-window before the last full window (overlap allowed).
  let at=g.subarray(0,n-1).lastIndexOf(g.subarray(n-M,n));
  if(at>=0){
    const p=n-M-at;
    while(at>0&&g[at-1]===g[at+p-1])--at;
    assert.equal(bad(at,M,p),null);
    const divisors=[];
    for(let t=1;t<p;t++)if(p%t===0){
      const witness=bad(at,M,t);assert.notEqual(witness,null);
      divisors.push([t,witness,g[witness],g[witness+t]]);
    }
    const last=at?[at-1,g[at-1],g[at-1+p]]:null;
    if(last)assert.notEqual(last[1],last[2]);
    return {M,p,onset:at,heaps:n,last,divisors};
  }
  if(stop>3000000)throw Error('increase length for '+S.join(','));
  stop*=2;
 }
}
function fifth(a,r,b){
 const L=a+r,J=L+1;
 if(b+1===L || r<a&&b%J===L-1)return b+1;
 if((r===a&&a>=2&&b===1)||(r<a&&r>=2&&b>1&&b%J===1)||
    (a<r&&((a>=2&&b===2*r+2)||(a>=3&&b===2*r+3))))return b+J;
 return 0;
}
function stat(row){return {row,count:0,heaps:0,lead:0,pure:0,leadPure:0,arithmetic:0,filtered:0,
  allInvariants:0,late:0,firstLong:0,short:0,sum:0,disagreements:0,examples:[]}}
function audit(row,a,r,b,t,full=false){
 let S=steps(row,a,r,b), L=a+r,T=2*L, M=S.at(-1), Q=row===1?b+a+2*r:row===2?b+r:row===3?b+r:row===4?b+L:b+L+1;
 let pass=row<=2?lead(a,r,b,row):true;
 let ev=play(S,Math.max(13*Q+M,13*(b+T+r)));
 let {p,onset:N}=ev;
 t.count++;t.heaps+=ev.heaps;t.pure+=+(N===0);t.lead+=+pass;t.leadPure+=+(pass&&N===0);
 const X=i=>g[13*i+6],Y=i=>g[13*i+8],Z=i=>g[13*i+10],D=i=>g[13*i+12],z=i=>Z(i)===3;
 let window=bad(0,M,13*Q);
 if(row===1&&pass){
   assert.equal(N===0,b===L);
   if(!N)assert.equal(p,13*(2*a+3*r));
   if(a<r&&b>=3*L&&b%T===L){
     t.firstLong++;
     for(let i=0;i<b;i++){
       assert.equal(z(i),z(i+Q)); assert.equal(Y(i)===3,Y(i+Q)===3);
     }
     let i=r;while(i<L&&Math.floor(i/a)%2===0)i++;
     assert(i<L);assert.equal(Y(i),5);
     assert.notEqual(Y(i+Q),5);
   }
 }
 if(row===2&&pass){
   assert.equal(!N,window===null);
   if(!N){assert.equal(p,13*Q);assert(p<=2*M)}
   let d=T-b%T;
   if(a<r&&0<d&&d<a){
     t.arithmetic++;
     let ok=true,miss=false;
     for(let j=b-a;j<b;j++){
       if(X(j)===3){miss=true;if(Z(j)!==4)ok=false}
       if(j+r>=b&&Z(j)===3&&D(j+r-b)!==3)ok=false;
     }
     if(miss&&ok){
       t.filtered++; assert(N>0);if(p===13*Q)t.late++;
       assert(z(Q-1)&&!z(b+d+L-1));
       // Check all seven predicates on the whole preperiod, a complete cycle, and the lags.
       const lim=Math.ceil((N+p)/13)+L+2*r;
       if(lim*13>ev.heaps){ev=play(S,lim*13);t.heaps+=ev.heaps;assert(ev.p===p&&ev.onset===N)}
       for(let i=0;i<lim;i++){
         let bad0=i>=L&&z(i)&&z(i-L);
         let bad1=i>=2*r&&z(i-2*r)===z(i)&&z(i-r)!==z(i);
         let bad2=i>=L+r&&z(i-L-r)&&!z(i-L)&&!z(i);
         let bad3=i>=L+r&&!z(i-r)&&z(i)&&!z(i-L-r);
         let bad4=i>=r&&z(i-r)&&!z(i)&&z(i-r+a);
         let bad5=i>=L+2*r&&z(i)&&z(i-r-L)&&!z(i-2*r-L);
         if(bad0||bad1||bad2||bad3||bad4||bad5)throw Error('invariant '+[a,r,b,i]);
       }
       t.allInvariants++;
     }
   }
 }
 if(row===5){
   let predict=fifth(a,r,b);
   let short=!N && 13*(b+1)%p===0;
   let sum=!N && 13*Q%p===0;
   t.short+=+short;t.sum+=+(!short&&sum);
   if((!N)!==!!predict || (!!predict&&13*predict%p!==0)){
     t.disagreements++;if(t.examples.length<15)t.examples.push({a,r,b,p,N,predict})
   }
 }
 if(full)return {row,a,r,b,S,lead:row<=2?pass:null,...ev,trial:13*Q,zeroWindowFirstFailure:window,
   trialTailAtOnset:13*Q%p===0};
}
let totals=[];
for(let row of [1,2,5]){
 const t=stat(row);
 for(let a=1;a<=size;a++)for(let r=1;r<=size;r++)for(let b=row===5?1:a+1;b<=size;b++)audit(row,a,r,b,t);
 totals.push(t)
}
const narrow=stat(2);
for(let a=2;a<=10;a++)for(let h=1;h<=3;h++)for(let u=2;u<=a;u++)
for(let j=1;j<=3;j++)for(let d=1;d<u;d++){
 const r=2*h*a+u,b=2*j*(a+r)-d;
 audit(2,a,r,b,narrow)
}
const controls=[[2,2,6,15],[2,4,12,31],[2,3,14,67],[2,2,3,5],[1,3,8,10],[1,3,8,11],
 [1,3,8,33],[3,1,2,7],[4,1,2,6],[5,2,2,1],[5,3,4,11],[5,5,3,10],[5,5,3,16]]
 .map(v=>audit(...v,stat(v[0]),true));
assert.deepEqual([controls[0].p,controls[0].onset],[273,232]);
for(const i of [7,8])assert.deepEqual([controls[i].trial,controls[i].p,controls[i].onset],[117,39,0]);
// The local R41 control word, encoded in two-bit digits, low digit first.
const R=[53,110,127], digits=0x940940942502501509405425425095095094254250250n;
const f=i=>Number((digits>>BigInt(2*(i%90)))&3n);
for(let i=127;i<217;i++){
 const opts=R.map(s=>f(i-s));let v=0;while(opts.includes(v))v++;assert.equal(f(i),v);
}
const ordinary=play(R,777,false);
const first=Array.from({length:127},(_,i)=>i).find(i=>g[i]!==f(i));
assert.equal(g[2],0);assert.equal(f(2),1);
console.log(JSON.stringify({size,node:process.version,totals,narrow,controls,
  R41:{moves:R,interior:90,first,at2:[g[2],f(2)],ordinary}},null,2));
