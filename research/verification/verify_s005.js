// Exact integer verifier, no solver or snake search. Run: node research/verification/verify_s005.js
function verify(){
const W=[[0],[-3,-10,-1,-8,1,-6,3,0],[-7,-14,-15,-20,-13,-18,-11],[-7,-14,-17,-22,-25,-30],[-2,-8,-14,-20,-26],[3,-1,-5,-9],[4,0,-4],[4,0],[1],[]];
const w=(r,k)=>r===k?0:r<k?W[r][k-r-1]:-W[k][r-k-1];
const E=[
[0],
[-1000000,1000000,-506233,1000000,-535603,1000000,-564972,1000000,1000000],
[231258,16269,-327121,-673246,-862935,-949882,-892305,-1000000,-921674],
[233350,120795,-119802,-360400,-600997,-713552,-826107,-922657,-1000000],
[432165,346285,162296,-21693,-205682,-389671,-573660,-757649,-843528],
[580119,450811,321504,192197,62889,-66418,-195725,-325033,-454340],
[571015,522481,473948,425414,376880,328347,279813,231280,182746],
[750127,701593,653059,604526,555992,231766,458925,410391,361858],
[925713,877179,828645,780112,731578,683044,634511,-97617,537443],
[1000000,1000000,1000000,953347,904813,561782,163941,759212,-18488]];
const Y=[[999989,-213531,-1000000,29370],[1000000,-453136,20622,22714]];
const z={e2:-223398,A:-634846,comp20:-42398,comp30:-22566,comp21:-102434,high0:-102434};
const assert=(v,msg)=>{if(!v)throw Error(msg)};
function* multisets(r,min=1,K=[]){if(!r){yield K;return;}for(let k=min;k<=9;k++)yield* multisets(r-1,k,[...K,k]);}
let low=0,count=0,maxima=Array(10).fill(-Infinity);
for(let r=1;r<=9;r++){
 if(r>=4){let l=r===4?6:4,M=Math.max(...Array.from({length:9},(_,i)=>w(r,i+1)+l*(i+1)));let upper=48-16*r-6*(r-2)*(r-3)+l*(2*(9-r)-r*(10-r))+r*M;assert(upper===[0,-1,0,0,-20,-6][r-4],"S004 high");}
 for(const K of multisets(r)){
  if(r===1&&K[0]===1)continue;
  const n=Array(10).fill(0);for(const k of K)n[k]++;
  const h=r-n[1],sum=K.reduce((a,b)=>a+b,0);
  for(let e=0;e<=2;e++)for(let t=0;t<=h*(h-1)/2;t++){
   const v=2*(9-r)-e-r*(10-r)+sum-2*t;
   if(v<0||v%2||v>2*Math.max(0,8-r))continue;
   const q=v/2;if(r===2&&e===0&&q===0)continue;
   const A=+(r===2&&e===0&&q===1&&t===0);
   const B=+(r===2&&((e===0&&q===1&&t===1)||(e===1&&q===0&&t===1)));
   const C=+(r===2&&e===1&&q===0&&t===0);
   if(r<=3){const P=48-16*r-2*q-9*e-6*(r-2)*(r-3)+8*t+K.reduce((a,k)=>a+w(r,k),0)-14*A-8*B-10*C;assert(P<=0,"S004 low");low++;}
   if(C)continue;
   if(B&&e===0&&!(K.join()==="2,4"||K.join()==="3,3"))continue;
   if(B&&e===1&&K.join()!=="2,3")continue;
   for(let p=0;p<2;p++){
    if((p===0&&e)||(p===1&&A))continue;
    let f=Y[p][0]+Y[p][1]*r+Y[p][2]*e+Y[p][3]*q;
    for(const k of K)f+=p===0?E[r][k-1]:-E[k][r-1];
    f+=-65257*t*(1-2*p)-213542*((r-2)*(r-3)-t);
    f+=z.e2*+(e===2)+z.A*A;
    const c2=+(r===2&&t===1&&n[2]>0&&K[r-1]>=6);
    const c3=r===3&&t<=2?Math.min(t,n[2]*(n[6]+n[7]+n[8]+n[9])):0;
    f+=z.comp20*(p===0?B*+(n[2]>0):-c2);
    f+=z.comp21*(p===1?B*+(n[2]>0):-c2);
    f+=z.comp30*(p===0?B*n[3]:-c3);
    const score=2*f+z.high0*(2*(p===0&&r>=6?t:0)-2*(p===0?B:0)-t+4*B);
    assert(Number.isSafeInteger(score)&&score<=0,"S005 local "+[p,r,e,q,t,K,score]);maxima[r]=Math.max(maxima[r],score);count++;
   }
  }
 }
}
assert(low===744&&count===122714,"counts");
assert(278*244-67716-28-30===58,"S004 margin");
const rhs=Y[0][0]*134+Y[0][1]*359+Y[0][3]*120+Y[1][0]*135+Y[1][1]*359+Y[1][2]*16+Y[1][3]*121-213542*160+2*z.e2+2*z.A;
assert(Object.values(z).every(v=>v<=0)&&rhs===384611&&rhs>0,"dual rhs");
return {low,count,maxima:maxima.slice(1),rhs};
}
console.log(verify());
