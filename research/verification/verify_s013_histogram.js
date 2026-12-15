// S013 independent histogram-first exact certificate audit.
'use strict';
const min=(...x)=>x.reduce((a,b)=>a<b?a:b), max=(...x)=>x.reduce((a,b)=>a>b?a:b);
const B=BigInt, C=n=>n*(n-1n)/2n, f=x=>x?1n:0n;
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const Y=[6628n,-2136n,-1178n,-906n,136n];
const W=[[1,2,38],[1,3,-234],[1,4,-476],[1,5,672],[1,7,1578],[2,3,-272],[2,4,-544],[2,5,-506],[3,4,-272],[3,5,-544],[3,6,-506],[3,7,-468],[3,8,-800],[4,5,-272],[4,6,-544],[4,7,-136],[4,8,-408]];
const I=[[2,6,408],[3,2,160],[3,9,86],[7,5,33],[8,3,370]];
const weight=Array.from({length:10},()=>Array(10).fill(0n));
for(const [a,b,w] of W){weight[a][b]=B(w);weight[b][a]=-B(w)}
function* hist(k,left,p=[]){if(k===9){yield [0,...p,left];return}for(let i=0;i<=left;i++)yield*hist(k+1,left-i,[...p,i])}
const counts=[], minima=[];let rejected=0;
for(let r=1;r<=9;r++){
 const R=B(r);let ct=0,mg=null;
 for(const hn of hist(1,r)){
  if(r===1&&hn[1])continue;
  const n=hn.map(B), h=R-n[1];
  let slo=0n,shi=0n,sk=0n,sw=0n,bad=false;
  for(let k=1;k<=9;k++){if(!hn[k])continue;const l=max(0n,R+B(k)-10n),u=k===1?0n:min(h-1n,B(k-1));if(l>u)bad=true;slo+=n[k]*l;shi+=n[k]*u;sk+=n[k]*B(k);sw+=n[k]*weight[r][k]}
  if(bad)continue;
  for(let E=0;E<=1;E++)for(let Q=0;Q<=Math.max(0,8-r);Q++){
   const e=B(E),q=B(Q),dt=2n*(9n-R)-e-R*(10n-R)+sk-2n*q;
   if(dt%2n||dt<0n||dt>2n*C(h)||dt<slo||dt>shi)continue;
   const t=dt/2n;
   if(r===2&&E===0&&Q===0||r===2&&E===1&&Q===0&&t===0n)continue;
   const a=f(r===2&&E===0&&Q===1&&t===0n),u=f(r===2&&E===0&&Q===1&&t===1n),z=f(r===2&&E===1&&Q===0&&t===1n);
   const b33=hn[3]===2, b24=hn[2]===1&&hn[4]===1,b23=hn[2]===1&&hn[3]===1;
   if(u&&!b33&&!b24||z&&!b23)continue;
   const b=u*f(b33),comp=f(r===2&&t===1n&&hn[2]>0&&hn.slice(7).some(Boolean));
   const g=[b-(r>=7?min(t,n[3]/2n):0n),z-(r>=8?min(t,n[2],2n*n[3]):0n),2n*u+z-(r>=7?min(2n*t,n[2]+n[3]+n[4]):0n),4n*b+z-(r>=7?2n*n[3]:0n),(u+z)*f(hn[2]>0)-comp];
   let rhs=dot(Y,[1n,R,e,q,(R-2n)*(R-3n)-t])+sw-dot([280n,272n,265n,70n,323n],g)-1450n*a;
   for(const [i,j,w] of I){if(r===i&&hn[j]){const o=h-n[j];rhs-=B(w)*max(0n,t-C(o),2n*t-o*(h-1n),n[j]*max(0n,R+B(j)-10n))}if(r===j&&hn[i])rhs+=B(w)*min(2n*t,n[i]*(h-1n),n[i]*B(i-1),t+C(n[i]))}
   const m=Q===0?9-r:Math.max(0,8-r-Q),cap=r>=4&&r<=6?([0n,0n,0n,1n,2n,5n][m]||0n):0n;
   const gap=220n*(f(r===3&&E===0&&Q===0&&t===0n)-cap)-rhs;
   if(gap<0n)throw Error(JSON.stringify({r,hn,E,Q,t:String(t),gap:String(gap)}));
   ct++;mg=mg===null?gap:min(mg,gap);
  }
 }
 counts.push(ct);minima.push(Number(mg));
}
const lower=dot(Y,[270n,734n,16n,240n,172n])-2900n;
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
if(!eq(counts,[7,67,334,978,2229,4370,7300,8383,7786])||!eq(minima,[0,0,0,0,620,1300,0,0,1795])||lower!==5940n)throw Error("unexpected totals");
console.log(JSON.stringify({counts,minima,total:counts.reduce((a,b)=>a+b),lower:String(lower),upper:"440",margin:String(lower-440n)}));
