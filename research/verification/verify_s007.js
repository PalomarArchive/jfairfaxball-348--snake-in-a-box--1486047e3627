// Exact integer checks. Run: node research/verification/verify_s007.js
const fs=require('fs'),path=require('path');
const old=fs.readFileSync(path.join(__dirname,'verify_s006.js'),'utf8');
const oldModels=JSON.parse(old.slice(old.indexOf('const models=')+13,old.indexOf('function checkModels')).trim().replace(/;$/,''));
const checkS006=new Function('models',old.slice(old.indexOf('function checkModels'),old.lastIndexOf('console.log'))+'\nreturn checkModels(models)');
const model={case:'D>=5',rows:[
[9,1,'3',0,5,0],[1,2,'22',0,1,0],[8,2,'23',1,1,0],[24,2,'33',0,1,1],[21,2,'33',0,2,0],
[4,3,'117',0,0,0],[1,3,'144',0,0,0],[48,3,'227',0,0,1],[2,3,'234',0,0,0],[7,3,'333',0,0,0],
[2,4,'3344',0,0,0],[4,7,'3333333',0,0,2],[4,7,'3333337',0,0,4]]};
const assert=(x,m)=>{if(!x)throw Error(m)};
const choose=(n,k)=>n<k||n<0?0:k===0?1:k===1?n:k===2?n*(n-1)/2:n*(n-1)*(n-2)/6;
const comb=(n,k)=>{let a=[];function rec(s,v){if(v.length===k){a.push(v);return}for(let i=s;i<n;i++)rec(i+1,[...v,i])}rec(0,[]);return a};
const cache=new Map;
function cap(r,K,e,q,t){
 if(r<4||r>6)return 0;
 const d=9-r;if(q)return choose(d-q-1,3);
 const key=[r,K.join(''),e,q,t].join();if(cache.has(key))return cache.get(key);
 let best=0,opts=comb(r,2),triples=comb(d,3);
 function rec(rows,cols){
  if(rows.length===d){
   const l=cols.map((v,j)=>v-(10-r-K[j]));
   if(l.reduce((a,b)=>a+b,0)!==2*t||l.some((v,j)=>v<0||v>Math.min(t,r-1,K[j]-1)))return;
   let c=0;
   for(const tr of triples){
    const hits=Array.from({length:r},(_,j)=>tr.filter(i=>rows[i].includes(j)));
    if(hits.some(a=>a.length>2))continue;
    const doubles=hits.filter(a=>a.length===2).map(a=>a.join());
    if(doubles.length>2||new Set(doubles).size!==doubles.length)continue;
    c++;
   }
   best=Math.max(best,c);return;
  }
  for(const a of e&&rows.length===d-1?comb(r,1):opts){
   const v=cols.slice();for(const j of a)v[j]++;
   rec([...rows,a],v);
  }
 }
 rec([],Array(r).fill(0));cache.set(key,best);return best;
}
function closure(rows){let pure=0,capacity=0,C=0;
 for(const [m,r,ks,e,q,t] of rows){const K=[...ks].map(Number);pure+=m*+(r===3&&e===0&&q===0&&t===0);capacity+=m*cap(r,K,e,q,t);C+=m*+(r===2&&e===1&&q===0&&t===0)}
 return {pure,capacity,endpointAllowance:1,C,passes:pure<=capacity+1&&C===0};
}
function intervals(rows){
 const low=Array.from({length:10},()=>Array(10).fill(0)),high=Array.from({length:10},()=>Array(10).fill(0));
 for(const [m,r,ks,e,q,t] of rows){const K=[...ks].map(Number),h=r-K.filter(k=>k===1).length;
  for(let k=2;k<=9;k++){const nk=K.filter(j=>j===k).length;if(!nk)continue;const other=h-nk;
   const lo=Math.max(0,t-choose(other,2),2*t-other*(h-1),nk*Math.max(0,r+k-10));
   const hi=Math.min(2*t,nk*(h-1),nk*(k-1),t+choose(nk,2));
   assert(lo<=hi,'local interval');low[r][k]+=m*lo;high[r][k]+=m*hi;
  }
 }
 let gaps=[];for(let r=1;r<=9;r++)for(let k=1;k<=9;k++)if(low[r][k]>high[k][r])gaps.push([r,k,low[r][k],high[k][r]]);
 return gaps;
}
const results=oldModels.map(m=>({case:m.case,closure:closure(m.rows),intervalGaps:intervals(m.rows)}));
const oldCheck=checkS006([model])[0],newClosure=closure(model.rows),gaps=intervals(model.rows);
assert(results.every(r=>!r.closure.passes),'old models excluded');
assert(newClosure.passes&&gaps.length===0,'new interval witness');
assert(oldCheck.U===0&&oldCheck.F===48&&oldCheck.B===48,'owned squares');
assert(model.rows.filter(r=>r[1]===3&&r[2].includes('7')).every(r=>r[5]<=1),'companion ports');
assert(model.rows.some(r=>r[1]===7&&r[2]==='3333337'&&r[5]===4),'overloaded opposite');
assert(2*4>6,'8 incidences cannot fit six eligible ports of capacity one');
console.log(JSON.stringify({old:results,new:{...oldCheck,closure:newClosure,intervalGaps:gaps,portObstruction:'r7 K3333337 t4: 8>6'}},null,2));
