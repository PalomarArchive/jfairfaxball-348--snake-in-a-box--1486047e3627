// Exact arithmetic and small labelled local graphs, not snake enumeration.
// Run: node research/verification/verify_s008.js
const fs=require('fs'),path=require('path');
const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8');
const src6=read('verify_s006.js'),src7=read('verify_s007.js');
const check6=new Function('models',src6.slice(src6.indexOf('function checkModels'),src6.lastIndexOf('console.log'))+'\nreturn checkModels(models)');
const get7=new Function('rows',src7.slice(src7.indexOf('const assert='),src7.indexOf('const results='))+'\nreturn {closure:closure(rows),intervals:intervals(rows)}');
const old6=JSON.parse(src6.slice(src6.indexOf('const models=')+13,src6.indexOf('function checkModels')).trim().replace(/;$/,''));
const old7=JSON.parse(JSON.stringify({case:'D>=5',rows:[[9,1,'3',0,5,0],[1,2,'22',0,1,0],[8,2,'23',1,1,0],[24,2,'33',0,1,1],[21,2,'33',0,2,0],[4,3,'117',0,0,0],[1,3,'144',0,0,0],[48,3,'227',0,0,1],[2,3,'234',0,0,0],[7,3,'333',0,0,0],[2,4,'3344',0,0,0],[4,7,'3333333',0,0,2],[4,7,'3333337',0,0,4]]}));
const assert=(v,m)=>{if(!v)throw Error(m)};
const sum=a=>a.reduce((s,v)=>s+v,0);
const add=(M,k,v)=>M.set(k,(M.get(k)||0)+v);
const B=(r,e,q,t)=>+(r===2&&t===1&&((e===0&&q===1)||(e===1&&q===0)));
function charge(a){return Math.max(0,Math.ceil(sum(a)/2),...a)}
function oldHigh(m){
 let forced=0,high=0,owned=0;
 for(const [n,r,K,e,q,t] of m.rows){
  owned+=n*B(r,e,q,t);
  if(r>=6){high+=n*t;forced+=n*charge([...K].map(Number).filter(k=>k>=6).map(k=>Math.max(0,r+k-10)))}
 }
 return {case:m.case,forced,available:high-owned,passes:forced<=high-owned};
}
const old=[...old6,old7].map(oldHigh);assert(old.every(o=>!o.passes),'all older models fail high-high charge');
// Rows: multiplicity, degree, sorted neighbouring degrees, mark, q, actual degrees in local square graph.
const model=[
[17,1,'3',0,5,[0]],[1,2,'22',0,1,[0,0]],[8,2,'23',1,1,[0,0]],[8,2,'33',0,1,[1,1]],[9,2,'33',0,2,[0,0]],
[6,3,'117',0,0,[0,0,0]],[5,3,'128',0,0,[0,1,1]],[8,3,'227',0,0,[0,1,1]],[18,3,'234',0,0,[0,0,0]],
[2,3,'238',0,0,[1,1,2]],[1,3,'238',0,0,[1,2,1]],[40,3,'333',0,0,[0,0,0]],
[9,4,'3344',0,0,[0,0,0,0]],[2,7,'3333333',0,0,[0,0,0,1,1,1,1]],[1,8,'33333333',0,0,[1,1,1,1,1,1,2,2]]];
// Exact generation of all simple local square graphs with a fixed labelled degree sequence.
function graphs(d){
 let out=[],rem=d.slice(),edges=[];
 function visit(i){
  while(i<rem.length&&rem[i]===0)i++;
  if(i===rem.length){out.push(edges.slice());return}
  let need=rem[i],avail=[];for(let j=i+1;j<rem.length;j++)if(rem[j]>0)avail.push(j);
  function pick(s,left){
   if(left===0){let saved=rem[i];rem[i]=0;visit(i+1);rem[i]=saved;return}
   for(let k=s;k<=avail.length-left;k++){let j=avail[k];rem[j]--;edges.push([i,j]);pick(k+1,left-1);edges.pop();rem[j]++}
  }
  pick(0,need)
 }
 visit(0);return out;
}
function checkPorts(rows){
 let profiles=[],ports=new Map(),high=0,owned=0,forced=0,demand=0,cap=0;
 for(const [n,r,ks,e,q,d] of rows){
  let K=[...ks].map(Number),t=sum(d)/2,b=B(r,e,q,t);
  assert(Number.isInteger(t)&&d.length===r,'square graph degree sum');
  profiles.push([n,r,ks,e,q,t]);
  for(let i=0;i<r;i++){assert(d[i]>=Math.max(0,r+K[i]-10)&&d[i]<=Math.min(r-1,K[i]-1),'edge square bounds');add(ports,[r,K[i],d[i]].join(','),n)}
  let gs=graphs(d);assert(gs.length>0,'square graph realizable');
  owned+=n*b;demand+=n*b*K.filter(k=>k===3).length;
  if(r>=6){high+=n*t;forced+=n*charge(d.filter((_,i)=>K[i]>=6))}
  if(r===3&&t<=2)cap+=n*Math.max(...gs.map(g=>g.filter(([i,j])=>Math.min(K[i],K[j])===2&&Math.max(K[i],K[j])>=7).length));
 }
 for(const [key,v] of ports){let [r,k,d]=key.split(',');assert(ports.get([k,r,d].join(','))===v,'edge count signature')}
 const base=check6([{case:'D>=5',rows:profiles}])[0],check=get7(profiles);
 assert(check.closure.passes&&check.intervals.length===0&&forced<=high-owned,'joint count/closure model');
 assert(demand===16&&cap===15,'companion pair obstruction');
 return {base,closure:check.closure,intervalGaps:check.intervals,signatures:ports.size,highCharge:{forced,available:high-owned},companion:{demand,capacity:cap}};
}
// A separate square-typed model satisfying full directed edge signatures but NOT three-face closure.
// Square entries: [local slot, local slot, opposite degree, owner flag].
const typed=[
[22,1,'3',0,5,[]],[7,2,'23',1,1,[]],[1,2,'33',0,1,[[0,1,7,'B']]],[1,2,'33',0,2,[]],
[7,3,'117',0,0,[]],[5,3,'126',0,0,[]],[2,3,'137',0,0,[[1,2,7,'U']]],[1,3,'137',0,0,[[1,2,3,'U']]],
[1,3,'226',1,0,[]],[2,3,'227',0,0,[[0,2,3,'B']]],[75,3,'333',0,0,[]],
[6,3,'337',0,0,[[0,1,3,'U'],[0,2,7,'U']]],[1,3,'337',0,0,[[0,1,7,'U'],[0,2,3,'U']]],
[1,6,'333333',0,0,[]],[1,7,'3333333',0,0,[[0,1,2,'B'],[2,3,3,'U']]],
[2,7,'3333337',0,0,Array.from({length:4},(_,j)=>[j,6,3,'U'])]];
function canonical(a){let all=[];for(let b of [a,a.slice().reverse()])for(let i=0;i<4;i++)all.push(b.slice(i).concat(b.slice(0,i)).join(''));return all.sort()[0]}
function checkTyped(rows){
 let profiles=[],ports=new Map(),corners=new Map(),types=new Set(),high=0,owned=0,forced=0;
 for(const [n,r,ks,e,q,S] of rows){
  let K=[...ks].map(Number),t=S.length,b=B(r,e,q,t),p=K.map(()=>[]),seen=new Set();
  profiles.push([n,r,ks,e,q,t]);owned+=n*b;
  for(const [i,j,o,f] of S){
   assert(0<=i&&i<j&&j<r&&!seen.has(i+','+j)&&Math.min(K[i],K[j],o)>=2,'actual pair');
   seen.add(i+','+j);p[i].push([K[j],o,f]);p[j].push([K[i],o,f]);
   let typ=canonical([r,K[i],o,K[j]]);types.add(typ+f);
   assert(f==='B'?typ==='2373'&&(r!==2||b):!b,'owner role');
   add(corners,[typ,f,r,Math.min(K[i],K[j]),Math.max(K[i],K[j]),o].join(','),n)
  }
  if(b)assert(t===1&&S[0][3]==='B','owner square');
  for(let i=0;i<r;i++){assert(p[i].length>=Math.max(0,r+K[i]-10)&&p[i].length<=Math.min(r-1,K[i]-1),'edge square counts');add(ports,JSON.stringify([r,K[i],p[i].slice().sort()]),n)}
  if(r>=6){high+=n*t;forced+=n*charge(p.filter((_,i)=>K[i]>=6).map(a=>a.length))}
 }
 for(const [key,v] of ports){let [r,k,p]=JSON.parse(key),rev=p.map(([a,b,f])=>[b,a,f]).sort();assert(ports.get(JSON.stringify([k,r,rev]))===v,'directed typed signature')}
 const squareCounts={};
 for(const tf of types){
  const typ=tf.slice(0,4),f=tf[4],a=[...typ].map(Number),cnt=new Map();
  for(let i=0;i<4;i++){let l=a[(i+3)%4],k=a[(i+1)%4];add(cnt,[typ,f,a[i],Math.min(l,k),Math.max(l,k),a[(i+2)%4]].join(','),1)}
  let N=null;for(const [k,v] of cnt){let z=2*(corners.get(k)||0)/v;assert(Number.isInteger(z)&&(N===null||N===z),'square corner balances');N=z}
  squareCounts[tf]=N;
 }
 const base=check6([{case:'D>=5',rows:profiles}])[0],check=get7(profiles);
 assert(sum(Object.values(squareCounts))===base.F&&forced<=high-owned&&!check.closure.passes,'square-only model');
 return {base,closure:check.closure,signatures:ports.size,squareCounts,highCharge:{forced,available:high-owned}};
}
console.log(JSON.stringify({oldHigh:old,degreePorts:checkPorts(model),typedSquareOnly:checkTyped(typed)},null,2));
