// S010 exact scaled rational witness, D>=4, not a snake. No solver.
const D=723585;
const rows=`
1 1 1 4 0 2 2894340
0 1 0 5 0 3 3316152
1 1 0 5 0 3 3926736
0 2 0 2 0 15 2894340
0 2 0 1 0 22 1447170
1 2 1 0 1 23 594960
1 2 1 1 0 23 4073814
0 2 0 1 1 24 170232
0 2 0 2 0 24 1179474
1 2 1 2 1 27 89244
0 2 0 3 1 28 594960
1 2 0 3 1 28 80988
0 2 0 1 1 33 18038123
0 2 0 2 0 33 18828527
1 2 0 1 1 33 15497420
1 2 0 2 0 33 15602234
1 2 1 1 1 34 2241546
0 2 0 2 1 35 1140384
1 2 0 2 1 35 1090230
1 3 0 0 0 126 1404738
1 3 1 0 0 127 176070
0 3 0 0 1 128 3926736
1 3 0 0 1 128 1140384
1 3 0 0 1 137 356976
1 3 1 0 1 138 237984
0 3 0 0 0 225 2439201
0 3 0 0 1 227 30399880
1 3 0 0 1 227 36076246
0 3 0 0 2 238 594960
0 3 0 0 0 333 3974211
1 3 0 0 0 333 3855219
1 3 1 0 0 334 178488
1 4 0 0 0 2255 500493
0 4 0 0 1 2257 1061277
1 4 0 0 1 2257 89244
1 4 0 0 3 2288 85116
0 4 0 0 1 2338 59496
0 4 0 0 3 2378 59496
1 5 0 0 2 22377 316647
1 5 0 0 4 22777 1140384
1 5 0 0 1 23347 1061277
0 5 0 0 5 24777 1090230
1 5 1 0 6 27777 59385
0 6 0 0 0 333333 234123
0 7 0 0 2 2333334 89244
0 7 0 0 2 3333333 577642
1 7 0 0 2 3333333 591478
1 7 1 0 2 3333334 1031529
0 7 0 0 3 3333335 5353263
1 7 0 0 3 3333335 3270690
1 7 0 0 5 3333348 89244
0 8 0 0 4 22333333 40494
1 8 0 0 4 22333333 297480
1 8 0 0 5 33333333 297480
0 8 0 0 7 33333337 89244
0 8 0 0 6 33333344 85116
1 8 0 0 6 33333344 59496
`.trim().split('\n').map(s=>{let [p,r,e,q,t,K,m]=s.split(' ');return [+p,+r,+e,+q,+t,K,+m]});
const assert=(b,m)=>{if(!b)throw Error(m)};
const c2=n=>n*(n-1)/2, sum=a=>a.reduce((a,b)=>a+b,0);
const V=Array.from({length:2},()=>Array(6).fill(0)), edge=Array.from({length:2},()=>Array(100).fill(0)), C={};
let Btot=0,pures=[0,0],caps=[0,0];
for(const [p,r,e,q,t,ks,m] of rows){
 const K=[...ks].map(Number),n=Array(10).fill(0);for(const k of K)n[k]++;
 const h=r-n[1],lo=K.map(k=>Math.max(0,r+k-10)),hi=K.map(k=>k===1?0:Math.min(h-1,k-1));
 assert(m>0&&K.length===r&&r>=1&&r<=9&&K.every(k=>k>=1&&k<=9)&&!(r===1&&ks==='1'),'profile');
 assert(e>=0&&e<=1&&(!e||p===1)&&e<=9-r&&q>=0&&q<=Math.max(0,8-r)&&t>=0&&t<=c2(h),'ranges');
 assert(2*q===2*(9-r)-e-r*(10-r)+sum(K)-2*t,'local balance');
 assert(lo.every((x,i)=>x<=hi[i])&&sum(lo)<=2*t&&2*t<=sum(hi),'ports');
 assert(!(r===2&&((e===0&&q===0)||(e&&q===0&&t===0))),'trap');
 const A=+(r===2&&e===0&&q===1&&t===0),u=+(r===2&&e===0&&q===1&&t===1),z=+(r===2&&e===1&&q===0&&t===1),v=+(r===2&&e===2&&q===0&&t===1),B=u+z+v,b33=u*+(ks==='33'),pure=+(r===3&&e===0&&q===0&&t===0);
 assert(!A||p===0,'A parity');assert(!u||['24','33'].includes(ks),'u');assert(!z||ks==='23','z');assert(!pure||n[1]<2,'two leaves');
 const isolated=q===0?9-r:Math.max(0,8-r-q),cap=r>=4&&r<=6?([0,0,0,1,2,5][isolated]||0):0,high=r>=7;
 [1,r,e,q,(r-2)*(r-3)-t,t].forEach((x,i)=>V[p][i]+=m*x);for(const k of K)edge[p][10*r+k]+=m;
 Btot+=m*B;pures[p]+=m*pure;caps[p]+=m*cap;
 const add=(k,x)=>{C[k]=(C[k]||0)+m*x},a=(pp,k,x)=>add(pp+':'+k,x);
 add('A',A);add('double',+(e===2));add('leafmarks',e*+(r===1));
 a(p,'closure',pure);a(1-p,'closure',-cap);
 a(p,'g1',b33-(high?Math.min(t,Math.floor(n[3]/2)):0));
 a(p,'g2',z-(r===8?Math.min(t,n[2],2*n[3]):0));
 a(p,'g3',2*u+z-(high?Math.min(2*t,n[2]+n[3]+n[4]):0));
 a(p,'g4',4*b33+z-(high?2*n[3]:0));
 a(p,'g2all',z+v-(high?Math.min(t,n[2]+n[3]+n[4]):0));
 a(p,'g3all',12*u+9*z+v*(n[3]?6:8)-(high?6*Math.min(2*t,n[2]+n[3]+n[4]):0));
 a(p,'g4all',4*b33+z+2*v*+(n[3]>0)-(high?2*n[3]:0));
 a(p,'k2',B*n[2]-(high?n[2]:0));a(p,'k3',(2*u+z+v)*n[3]-(high?2*n[3]:0));a(p,'k4',(3*u+v)*n[4]-(high?3*n[4]:0));
 a(p,'Btot',B-(high?t:0));a(p,'hiLower',B-(high?t:0));
 for(let k=1;k<=9;k++)add('Aport:'+k,A*n[k]-(p===1&&r===k&&n[2]&&!B?e:0));
 const cap3u=r===3&&t<=2&&!n[1]?Math.min(t,n[2],sum(n.slice(7))):0;
 a(p,'ucomp3',2*b33);a(1-p,'ucomp3',-cap3u);a(p,'ucomp4',u*n[4]);a(1-p,'ucomp4',-(r===4&&t>=2&&t<=4&&!n[1]?Math.min(t-1,n[2],sum(n.slice(7))):0));
 a(p,'extra2',2*b33-(r===2&&t===0?n[3]:0));a(1-p,'extra2',-(r===3&&n[2]===2&&sum(n.slice(7))===1?0:cap3u));
 a(p,'zextra',z-(e&&r%2?n[3]:0));a(p,'zcomp2',z);a(1-p,'zcomp2',-+(r===2&&t===1&&n[2]&&K[r-1]===8));
 a(p,'zcomp3',z);a(1-p,'zcomp3',-(r===3&&t<=2&&!n[1]?Math.min(t,n[2]*n[8]):0));
 for(let mask=0;mask<16;mask++){let val=z;[1,3,5,7].forEach((k,j)=>{if(mask>>j&1)val-=p===1&&r===k&&e&&(k!==1||e===2)?n[3]:0;else val-=+(p===0&&r===3&&t>=1&&t<=2&&ks===[2,8,k].sort((a,b)=>a-b).join(''));});add('zmatch:'+mask,val);}
 for(const k of [2,3,4]){a(p,'c'+k,B*n[k]);let capacity=k===2?+(r===2&&t===1&&n[2]&&K[r-1]>=7):r===k&&t<=2*(k-2)?Math.min(t,n[2]*sum(n.slice(7))):0;a(1-p,'c'+k,-capacity);}
 for(let pp=0;pp<2;pp++)a(pp,'hi',4*B-t+(pp===p?2*(high?t:0)-2*B:0));
 const L=high?lo.filter((v,i)=>K[i]>=7):[];a(p,'hh',Math.max(0,...L,Math.ceil(sum(L)/2))-(high?t:0)+B);
 for(let k=2;k<=9;k++)if(r>=2&&n[k]){const nk=n[k],o=h-nk;const l=Math.max(0,t-c2(o),2*t-o*(h-1),nk*Math.max(0,r+k-10)),v=Math.min(2*t,nk*(h-1),nk*(k-1),t+c2(nk));a(p,'I:'+r+':'+k,l);a(1-p,'I:'+k+':'+r,-v);}
}
assert(rows.length===57,'support');
for(let p=0;p<2;p++)assert(V[p].slice(0,4).join()===[(135+p)*D,375*D,16*p*D,(119+p)*D].join(),'moments');
assert(V[0][4]+V[1][4]===184*D&&V[0][5]===V[1][5],'square moments');
for(let r=1;r<=9;r++)for(let k=1;k<=9;k++)assert(edge[0][10*r+k]===edge[1][10*k+r],'degree handshake');
for(const [k,v] of Object.entries(C)){const bound=({A:2,leafmarks:4,'0:closure':2,'1:zcomp3':2}[k]||0)*D;assert(Number.isSafeInteger(v)&&v<=bound,k+': '+v+' > '+bound);}
assert(V[0][5]+V[1][5]===2*80901587,'F');assert((V[0][5]+V[1][5])/4>=Btot,'U');
console.log({support:rows.length,denominator:D,moments:V,F:[80901587,2*D],B:[Btot,D],pure:pures,cap:caps,cutRows:Object.keys(C).length,scaledMarkedLeaves:C.leafmarks});
