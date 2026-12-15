// S012 independent column-first exact check of local aggregates and target capacities.
const c2=n=>n*(n-1)/2, pc=n=>{let c=0;while(n){n&=n-1;c++}return c}, sum=a=>a.reduce((x,y)=>x+y,0);
const assert=(b,m)=>{if(!b)throw Error(m)};
function targetTable(r){
 const m=9-r, all=(1<<m)-1, triples=[], fours=[];
 for(let b=0;b<=all;b++){if(pc(b)===3)triples.push(b);if(pc(b)===4)fours.push(b)}
 const fm=fours.map(b=>triples.reduce((s,t,i)=>s|((t&b)===t?1<<i:0),0));
 const fam=[];
 for(let f=0;f<(1<<triples.length);f++){
  if(fm.some(b=>pc(b&f)>2))continue;
  const ids=triples.map((_,i)=>i).filter(i=>f>>i&1), unique={};
  for(const i of ids){let u=0;for(let a=0;a<m;a++)if(triples[i]>>a&1){const pair=triples[i]^(1<<a);if(ids.every(j=>j===i||(triples[j]&pair)!==pair))u|=1<<a}unique[i]=u}
  fam.push({f,ids,unique})
 }
 const table={},rows=Array(m).fill(0),cols=[];let matrices=0;
 function visit(j){
  if(j===r){
   if(rows.some(x=>x!==2))return;matrices++;
   const K=cols.map(x=>10-r-pc(x)).sort((a,b)=>a-b).join('');let mask=0;const possible=[];
   for(let i=0;i<triples.length;i++){const T=triples[i],hits=cols.map(c=>c&T),d=hits.filter(x=>pc(x)===2);if(hits.some(x=>pc(x)===3)||d.length>2||new Set(d).size!==d.length)continue;mask|=1<<i;possible[i]=d.reduce((a,b)=>a&b,T)}
   const v=table[K]??[0,0];
   for(const f of fam)if((f.f&mask)===f.f){v[0]=Math.max(v[0],f.ids.length);v[1]=Math.max(v[1],f.ids.length+f.ids.filter(i=>f.unique[i]&possible[i]).length)}
   table[K]=v;return
  }
  for(let b=0;b<=all;b++){
   let ok=true;for(let i=0;i<m;i++){rows[i]+=(b>>i)&1;if(rows[i]>2||rows[i]+r-j-1<2)ok=false}
   if(ok){cols.push(b);visit(j+1);cols.pop()}
   for(let i=0;i<m;i++)rows[i]-=(b>>i)&1;
  }
 }
 visit(0);assert(matrices===({4:7776,5:10000,6:3375})[r],'matrix count');return table
}
const tab={4:targetTable(4),5:targetTable(5),6:targetTable(6)};
assert(JSON.stringify(tab[4]['3344'])==='[4,8]'&&JSON.stringify(tab[4]['2255'])==='[3,3]'&&JSON.stringify(tab[4]['3335'])==='[4,4]','target table');
function newCuts(data,D){
 const G={};
 for(const line of data.trim().split('\n')){
  const [p,r,e,q,t,ks,m]=line.split(' ').map(Number),K=String(ks).split('').map(Number),n=Array(10).fill(0);for(const k of K)n[k]++;
  const h=r-n[1],high=r>=7,H=high?t:0,u=+(r===2&&e===0&&q===1&&t===1),z=+(r===2&&e===1&&q===0&&t===1),v=+(r===2&&e===2&&q===0&&t===1),B=u+z+v,b33=u*+(ks===33);
  assert(r<3||r+sum(K.slice(0,3))>=12,'Hashimoto star');
  const pure=+(r===3&&e===0&&q===0&&t===0),src=+(r===3&&t===1&&ks===137),linked=+(r===3&&e===q&&q===0&&t===1&&n[1]===1),low=+(r===3&&e===0&&q===0&&((t===1&&ks===128)||(t===0&&ks===126))),leaf=+(r===1&&e>0&&ks===3),iso=q===0?9-r:Math.max(0,8-r-q);
  let cap=r>=4&&r<=6?([0,0,0,1,2,5][iso]||0):0,weighted=2*cap;
  if(r>=4&&r<=6&&e===0&&q===0&&t===0){const a=tab[r][String(ks)]??[0,0];cap=Math.min(cap,a[0]);weighted=Math.min(2*cap,a[1])}
  const joint=r===4?2*cap:r>=5&&r<=7?c2(iso):0;
  const add=(pp,k,x)=>{const key=pp+':'+k;G[key]=(G[key]||0)+m*x};
  add(p,'closure',pure);add(1-p,'closure',-cap);
  add(p,'leafhigh',2*(B-H));add(1-p,'leafhigh',src);
  add(p,'partner',src);add(1-p,'partner',-(r===3&&!src?Math.min(n[3],2*t):0)-(r===7?Math.min(t,n[3]*n[7]):0));
  add(p,'highshare',B-H-(r===3?Math.min(t,c2(n[3])):0));add(1-p,'highshare',src);
  add(p,'jointport',4*b33+z+2*v*+(n[3]>0)-(high?2*n[3]:0));add(1-p,'jointport',2*src);
  add(p,'leafLow',low);add(1-p,'leafLow',-leaf);
  add(p,'jointclosure',6*pure+3*linked);add(1-p,'jointclosure',-3*joint-(r===1&&ks===3?q+e:0));
  add(p,'pureleaf',pure*(1+ +(n[1]===1)));add(1-p,'pureleaf',-weighted);
 }
 const bounds={'0:closure':2,'0:jointclosure':24,'0:pureleaf':4};return Object.fromEntries(Object.entries(G).map(([k,v])=>{assert(Number.isSafeInteger(v),'integer');return [k,v-(bounds[k]||0)*D]}))
}
function execute(old,data,log){
 const oldCheck=new Function('console',old.split('\ncheck(0,')[0]+'\nreturn check;')({log});
 for(const [i,c] of data.entries()){
  oldCheck(c.caseCount,c.denominator,[46,40][i],c.rows);const gaps=newCuts(c.rows,c.denominator);assert(Object.values(gaps).every(x=>x<=0),'S012 cuts '+JSON.stringify(gaps));log({case:c.caseCount,gaps})
 }
 for(const [i,D] of [46786596,124281926].entries()){const gaps=newCuts(old.split('\x60')[1+2*i],D);assert(gaps['0:leafhigh']>0||gaps['1:leafhigh']>0,'old high exclusion');log({oldCase:i*2,denominator:D,gaps})}
}

const fs=require('node:fs'),path=require('node:path');
execute(fs.readFileSync(path.join(__dirname,'verify_s011.js'),'utf8'),JSON.parse(fs.readFileSync(path.join(__dirname,'s012_witnesses.json'),'utf8')),console.log);
