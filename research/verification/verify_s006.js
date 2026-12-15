// Run: node research/verification/verify_s006.js (exact integer arithmetic, no solver)
const fs=require('fs'), path=require('path');
const src=fs.readFileSync(path.join(__dirname,'verify_s005.js'),'utf8');
const E=JSON.parse(src.match(/const E=(\[[\s\S]*?\]);/)[1]),Y=JSON.parse(src.match(/const Y=(\[[\s\S]*?\]);/)[1]);
function verify(E,Y){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let maxima=Array(10).fill(-Infinity),count=0,low=0;
 function visit(r,K,start){if(K.length<r){for(let j=start;j<=9;j++)visit(r,[...K,j],j);return;}if(r===1&&K[0]===1)return;
 const n=Array(10).fill(0);for(const k of K)n[k]++;let h=r-n[1],sum=K.reduce((a,b)=>a+b,0);
 for(let e=0;e<=2;e++)for(let q=0;q<=Math.max(0,8-r);q++){let t=(2*(9-r)-e-r*(10-r)+sum-2*q)/2;if(!Number.isInteger(t)||t<0||t>h*(h-1)/2||r===2&&e===0&&q===0)continue;
 let A=+(r===2&&e===0&&q===1&&t===0),B=+(r===2&&((e===0&&q===1&&t===1)||(e===1&&q===0&&t===1))),C=+(r===2&&e===1&&q===0&&t===0);
 if(C||B&&(e===0?!["2,4","3,3"].includes(K.join()):K.join()!=="2,3"))continue;
 let c2=+(r===2&&t===1&&n[2]>0&&K[r-1]>=6),c3=r===3&&t<=2?Math.min(t,n[2]*n.slice(6).reduce((a,b)=>a+b,0)):0;
 for(let p=0;p<=1;p++){if(p===0&&e||p===1&&A)continue;
 let f=Y[p].reduce((a,v,i)=>a+v*[1,r,e,q][i],0)+K.reduce((a,k)=>a+(p===0?E[r][k-1]:-E[k][r-1]),0)-65257*t*(1-2*p)-213542*((r-2)*(r-3)-t)-223398*(e===2)-634846*A-42398*(p===0?B*(n[2]>0):-c2)-102434*(p===1?B*(n[2]>0):-c2)-22566*(p===0?B*n[3]:-c3);
 let score=2*f-102434*(2*(p===0&&r>=6?t:0)-2*(p===0?B:0)-t+4*B);
 assert(Number.isSafeInteger(score)&&score<=0,"S005 local");count++;if(r<=3)low++;maxima[r]=Math.max(maxima[r],score);}}}
 for(let r=1;r<=9;r++)visit(r,[],1);
 let rhs=Y[0].reduce((a,v,i)=>a+v*[134,359,0,120][i],0)+Y[1].reduce((a,v,i)=>a+v*[135,359,16,121][i],0)-213542*160-223398*2-634846*2;
 assert(count===122714&&rhs===384611&&low===1000,"S005 totals");
 let dp=[];let feasible=0;
 for(let p=0;p<2;p++)for(let r=4;r<=9;r++){let d=new Map([["0,0",0]]);for(let j=0;j<r;j++){let next=new Map;for(const [key,v] of d){let [a,b]=key.split(",").map(Number);for(let k=1;k<=9;k++){let nk=[a+ +(k===1),b+k].join(),nv=v+2*(p===0?E[r][k-1]:-E[k][r-1]);next.set(nk,Math.max(next.get(nk)??-Infinity,nv));}}d=next;}
 let max=-Infinity,n=0;for(const [key,v] of d){let [a,b]=key.split(",").map(Number),h=r-a;for(let e=0;e<=(p===0?0:2);e++)for(let q=0;q<=Math.max(0,8-r);q++){let t=(2*(9-r)-e-r*(10-r)+b-2*q)/2;if(!Number.isInteger(t)||t<0||t>h*(h-1)/2)continue;let f=2*(Y[p][0]+Y[p][1]*r+Y[p][2]*e+Y[p][3]*q-65257*t*(1-2*p)-213542*((r-2)*(r-3)-t)-223398*(e===2))+v-102434*(2*(p===0&&r>=6?t:0)-t);max=Math.max(max,f);n++;}}
 assert(max<=0,"DP maximum");feasible+=n;dp.push([p,r,d.size,n,max]);}
 assert(feasible===2369,"DP count");
 return {count,low,maxima:maxima.slice(1),rhs,dp,compressed:low+feasible};
}
const models=[
  {
    "case": "D>=5",
    "rows": [
      [
        1,
        1,
        "2",
        1,
        4,
        0
      ],
      [
        11,
        1,
        "3",
        0,
        5,
        0
      ],
      [
        1,
        2,
        "14",
        1,
        1,
        0
      ],
      [
        1,
        2,
        "22",
        0,
        1,
        0
      ],
      [
        5,
        2,
        "23",
        1,
        1,
        0
      ],
      [
        1,
        2,
        "26",
        0,
        3,
        0
      ],
      [
        17,
        2,
        "33",
        0,
        1,
        1
      ],
      [
        17,
        2,
        "33",
        0,
        2,
        0
      ],
      [
        5,
        3,
        "117",
        0,
        0,
        0
      ],
      [
        1,
        3,
        "126",
        0,
        0,
        0
      ],
      [
        1,
        3,
        "226",
        1,
        0,
        0
      ],
      [
        34,
        3,
        "227",
        0,
        0,
        1
      ],
      [
        2,
        3,
        "234",
        0,
        0,
        0
      ],
      [
        29,
        3,
        "333",
        0,
        0,
        0
      ],
      [
        1,
        3,
        "366",
        0,
        0,
        3
      ],
      [
        1,
        4,
        "2336",
        0,
        0,
        0
      ],
      [
        1,
        6,
        "233334",
        0,
        0,
        0
      ],
      [
        3,
        7,
        "3333333",
        0,
        0,
        2
      ],
      [
        3,
        7,
        "3333337",
        0,
        0,
        4
      ]
    ]
  },
  {
    "case": "D=3",
    "rows": [
      [
        2,
        1,
        "2",
        1,
        4,
        0
      ],
      [
        14,
        1,
        "3",
        0,
        5,
        0
      ],
      [
        1,
        2,
        "12",
        1,
        0,
        0
      ],
      [
        1,
        2,
        "14",
        1,
        1,
        0
      ],
      [
        2,
        2,
        "23",
        1,
        1,
        0
      ],
      [
        1,
        2,
        "26",
        0,
        3,
        0
      ],
      [
        10,
        2,
        "33",
        0,
        1,
        1
      ],
      [
        11,
        2,
        "33",
        0,
        2,
        0
      ],
      [
        6,
        3,
        "117",
        0,
        0,
        0
      ],
      [
        2,
        3,
        "126",
        0,
        0,
        0
      ],
      [
        20,
        3,
        "227",
        0,
        0,
        1
      ],
      [
        2,
        3,
        "236",
        0,
        1,
        0
      ],
      [
        54,
        3,
        "333",
        0,
        0,
        0
      ],
      [
        2,
        3,
        "334",
        1,
        0,
        0
      ],
      [
        1,
        3,
        "337",
        0,
        2,
        0
      ],
      [
        1,
        4,
        "2336",
        0,
        0,
        0
      ],
      [
        1,
        6,
        "233334",
        0,
        0,
        0
      ],
      [
        3,
        7,
        "3333333",
        0,
        0,
        2
      ],
      [
        1,
        7,
        "3333337",
        0,
        0,
        4
      ]
    ]
  }
];
function checkModels(models){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const W=[[],[-3,-10,-1,-8,1,-6,3,0],[-7,-14,-15,-20,-13,-18,-11],[-7,-14,-17,-22,-25,-30],[-2,-8,-14,-20,-26],[3,-1,-5,-9],[4,0,-4],[4,0],[1],[]];
 const w=(r,k)=>r===k?0:r<k?W[r][k-r-1]:-W[k][r-k-1];
 return models.map(({case:label,rows})=>{
 let v=[0,0,0,0,0,0],edge=Array.from({length:10},()=>Array(10).fill(0)),cut=Array(22).fill(0),Btot=0,A=0,C=0,H=0,high=0,R=0,hist=Array(10).fill(0);
 for(const [m,r,ks,e,q,t] of rows){const K=ks.split("").map(Number),n=Array(10).fill(0);for(const k of K)n[k]++;let h=r-n[1];assert(m>0&&K.length===r&&!(r===1&&K[0]===1)&&e>=0&&e<=1&&q>=0&&q<=Math.max(0,8-r)&&t>=0&&t<=h*(h-1)/2,"profile");assert(2*q===2*(9-r)-e-r*(10-r)+K.reduce((a,b)=>a+b,0)-2*t&&!(r===2&&e===0&&q===0),"identity");
 let a=+(r===2&&e===0&&q===1&&t===0),b=+(r===2&&e===0&&q===1&&t===1),z=+(r===2&&e===1&&q===0&&t===1),c=+(r===2&&e===1&&q===0&&t===0),B=b+z;
 assert(!b||["24","33"].includes(ks),"unmarked B");assert(!z||ks==="23","marked B");
 const c2=+(r===2&&t===1&&n[2]>0&&K[r-1]>=7),c2m=+(r===2&&t===1&&n[2]>0&&K[r-1]>=8),c3=r===3&&t<=2?Math.min(t,n[2]*n.slice(7).reduce((a,b)=>a+b,0)):0,c3m=r===3&&t<=2?Math.min(t,n[2]*n.slice(8).reduce((a,b)=>a+b,0)):0,c4=r===4&&t<=4?Math.min(t,n[2]*n.slice(7).reduce((a,b)=>a+b,0)):0;
 const o24=r>=7?Math.min(t,n[2]*n[4]):0,o33=r>=7?Math.min(t,n[3]*(n[3]-1)/2):0,o23=r>=8?Math.min(t,n[2]*n[3]):0;
 const zcuts=[B*(n[2]>0)-c2,z-c2m,B*n[3]-c3,z-c3m,b*(ks==="24")-c4,b*(ks==="24")-o24,b*(ks==="33")-o33,z-o23,B-Math.min(t,o24+o33+o23),c-+(r===1&&e===1&&ks==="2"),...Array.from({length:9},(_,j)=>a*n[j+1]-+(r===j+1&&e===1&&n[2]>0))];
 zcuts.forEach((x,j)=>cut[j]+=m*x);[1,r,e,q,(r-2)*(r-3)-t,t].forEach((x,j)=>v[j]+=m*x);for(let k of K)edge[r][k]+=m;
 A+=m*a;Btot+=m*B;C+=m*c;H+=m*K.filter(k=>(k^r)&1).length;high+=m*(r>=6?t:0);hist[r]+=m;
 const P=48-16*r-2*q-9*e-6*(r-2)*(r-3)+8*t+K.reduce((s,k)=>s+w(r,k),0)-14*a-8*B-10*c;assert(P<=0,"S004 P");R-=m*P;
 }
 assert(v.slice(0,5).join()==="135,367,8,120,86","parity moments");
 for(let r=1;r<=9;r++)for(let k=1;k<=9;k++)assert(edge[r][k]===edge[k][r],"cross edge balance");
 const F=v[5]/2,U=F-2*Btot;assert(Number.isInteger(F)&&U>=0&&A<=1&&C<=(label==="D>=5"?0:1),"ownership");
 assert(high>=Btot&&high<=Btot+2*U,"actual high cut");
 assert(H>=(label==="D>=5"?16:14)&&H%2===0&&cut.every(x=>x<=0),"capacity cuts");
 assert(2*R+8*U===440+28*A+20*C,"residual");
 return {case:label,F,U,A:2*A,B:2*Btot,C:2*C,H,R:2*R,highPerParity:high,histPerParity:hist.slice(1),cuts:cut.slice(0,19)};
 });
}
console.log(JSON.stringify({audit:verify(E,Y),models:checkModels(models)},null,2));
