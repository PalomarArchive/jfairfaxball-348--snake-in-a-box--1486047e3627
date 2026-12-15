// Exact integer certificate, no solver. Run node research/verification/verify_s009.js
'use strict';
const assert=require('node:assert/strict');
const Y=[6628,-2136,-1178,-906,136];
const E={'1,2':38,'1,3':-234,'1,4':-476,'1,5':672,'1,7':1578,'2,3':-272,'2,4':-544,'2,5':-506,'3,4':-272,'3,5':-544,'3,6':-506,'3,7':-468,'3,8':-800,'4,5':-272,'4,6':-544,'4,7':-136,'4,8':-408};
const J=[[2,6,408],[3,2,160],[3,9,86],[7,5,33],[8,3,370]];
const c2=n=>n*(n-1)/2;
const sum=a=>a.reduce((a,b)=>a+b,0);
const edge=(r,k)=>r<k?(E[[r,k]]||0):r>k?-(E[[k,r]]||0):0;
function* multisets(n,lo=1){if(n===0){yield [];return}for(let k=lo;k<=9;k++)for(let K of multisets(n-1,k))yield [k,...K]}
function interval(r,k,n,t){
 const nk=n[k],h=r-n[1];if(!nk||k===1)return [0,0];const other=h-nk;
 return [Math.max(0,t-c2(other),2*t-other*(h-1),nk*Math.max(0,r+k-10)),Math.min(2*t,nk*(h-1),nk*(k-1),t+c2(nk))];
}
function verify(usePortFilter=true){
 let count=0,gaps=Array(10).fill(Infinity),counts=Array(10).fill(0),violations=0,example;
 for(let r=1;r<=9;r++)for(const K of multisets(r)){
  if(r===1&&K[0]===1)continue;
  const n=Array(10).fill(0);for(let k of K)n[k]++;
  const h=r-n[1],lo=K.map(k=>Math.max(0,r+k-10)),hi=K.map(k=>k===1?0:Math.min(h-1,k-1));
  if(usePortFilter&&lo.some((v,i)=>v>hi[i]))continue;
  for(let e=0;e<=1;e++)for(let t=0;t<=c2(h);t++){
   if(usePortFilter&&(2*t<sum(lo)||2*t>sum(hi)))continue;
   const num=2*(9-r)-e-r*(10-r)+sum(K)-2*t;
   if(num<0||num%2||num>2*Math.max(0,8-r))continue;
   const q=num/2;
   if(r===2&&e===0&&q===0)continue;
   const A=+(r===2&&e===0&&q===1&&t===0),u=+(r===2&&e===0&&q===1&&t===1),z=+(r===2&&e===1&&q===0&&t===1);
   if(r===2&&e===1&&q===0&&t===0)continue;
   if(u&&K.join()!=='2,4'&&K.join()!=='3,3'||z&&K.join()!=='2,3')continue;
   const b33=u*+(K.join()==='3,3'),B=u+z;
   const pure=+(r===3&&e===0&&q===0&&t===0);
   const d=9-r,m=q===0?d:Math.max(0,d-q-1);
   const cap=r>=4&&r<=6?([0,0,0,1,2,5][m]||0):0;
   const M=(r-2)*(r-3)-t;
   let rhs=sum(Y.map((v,i)=>v*[1,r,e,q,M][i]))+sum(K.map(k=>edge(r,k)));
   rhs-=280*(b33-(r>=7?Math.min(t,Math.floor(n[3]/2)):0));
   rhs-=272*(z-(r>=8?Math.min(t,n[2],2*n[3]):0));
   rhs-=265*(2*u+z-(r>=7?Math.min(2*t,n[2]+n[3]+n[4]):0));
   rhs-=70*(4*b33+z-(r>=7?2*n[3]:0));
   rhs-=1450*A;
   const comp2=+(r===2&&t===1&&n[2]>0&&K[r-1]>=7);
   rhs-=323*(B*+(n[2]>0)-comp2);
   for(const [a,b,c] of J){rhs-=c*((r===a?interval(r,b,n,t)[0]:0)-(r===b?interval(r,a,n,t)[1]:0));}
   const gap=220*(pure-cap)-rhs;
   assert(Number.isSafeInteger(gap));
   if(gap<0){violations++;example??={r,K,e,q,t,gap};}
   gaps[r]=Math.min(gaps[r],gap);counts[r]++;count++;
  }
 }
 const lower=sum(Y.map((v,i)=>v*[270,734,16,240,172][i]))-1450*2;
 assert.equal(lower,5940);assert(lower>220*2);
 if(usePortFilter){assert.equal(count,31454);assert.equal(violations,0);assert.deepEqual(counts.slice(1),[7,67,334,978,2229,4370,7300,8383,7786]);assert.deepEqual(gaps.slice(1),[0,0,0,0,620,1300,0,0,1795]);}
 return {count,counts:counts.slice(1),minGaps:gaps.slice(1),violations,example,lower,closureUpper:440,margin:lower-440};
}
console.log(JSON.stringify({filtered:verify(true),unfiltered:verify(false)},null,2));
