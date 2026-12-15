// Exact S010 witness excesses, no solver.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const rows=fs.readFileSync(path.join(__dirname,'verify_s010.js'),'utf8').split('`')[1].trim().split('\n').map(x=>x.split(' ').map(Number));
const S=[{B:0,O:0,W:0,C:0,N:0,L:0},{B:0,O:0,W:0,C:0,N:0,L:0}];
for(const [p,r,e,q,t,K,m] of rows){
const k=String(K).split('').map(Number),n3=k.filter(x=>x===3).length,n2=k.filter(x=>x===2).length,nh=k.filter(x=>x>=7).length,v=S[p],u=r===2&&e===0&&q===1&&t===1,z=r===2&&e===1&&q===0&&t===1,d=r===2&&e===2&&q===0&&t===1,cheap=r===3&&n2===2&&nh===1;
v.B+=m*+(u&&K===33);v.O+=m*(r===3&&t<=2&&!k.includes(1)&&!cheap?Math.min(t,n2,nh):0);v.W+=m*+(r===2&&t===0&&n3>0);v.C+=m*+(cheap&&t===1);v.N+=m*+(r===2&&t===1&&n3>0&&!u&&!z&&!d);v.L+=m*(r===2&&t===0?n3:0);
}
const gaps=S.map((v,p)=>{const o=S[1-p];return [4*v.B-3*o.O-2*v.W,2*o.C+4*v.B-4*o.O-v.N-4*v.W,2*o.C-2*v.L-v.N]});
assert.deepEqual(gaps,[[34495438,67850492,-4302000],[20852704,38373632,-13088580]]);console.log({denominator:723585,gaps});
