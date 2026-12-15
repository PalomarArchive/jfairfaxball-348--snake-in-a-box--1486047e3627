// S011 exact scaled-integer check; independent of Python LP matrix discovery.
function check(caseCount,D,expected,data){
const rows=data.trim().split('\n').map(s=>{let [p,r,e,q,t,K,m]=s.split(' ');return [+p,+r,+e,+q,+t,K,+m]});
const assert=(b,m)=>{if(!b)throw Error(m)};
const c2=n=>n*(n-1)/2, sum=a=>a.reduce((a,b)=>a+b,0);
const V=Array.from({length:2},()=>Array(6).fill(0)), edge=Array.from({length:2},()=>Array(100).fill(0)), C={};
let Btot=0,pures=[0,0],caps=[0,0];
for(const [p,r,e,q,t,ks,m] of rows){
 const K=[...ks].map(Number),n=Array(10).fill(0);for(const k of K)n[k]++;
 const h=r-n[1],lo=K.map(k=>Math.max(0,r+k-10)),hi=K.map(k=>k===1?0:Math.min(h-1,k-1));
 assert(m>0&&K.length===r&&r>=1&&r<=9&&K.every(k=>k>=1&&k<=9)&&!(r===1&&ks==='1'),'profile');
 assert(e>=0&&e<=2&&(!e||p===1)&&e<=9-r&&q>=0&&q<=Math.max(0,8-r)&&t>=0&&t<=c2(h),'ranges');
 assert(2*q===2*(9-r)-e-r*(10-r)+sum(K)-2*t,'local balance');
 assert(lo.every((x,i)=>x<=hi[i])&&sum(lo)<=2*t&&2*t<=sum(hi),'ports');
 assert(!(r===2&&((e===0&&q===0)||(e&&q===0&&t===0))),'trap');
 const A=+(r===2&&e===0&&q===1&&t===0),u=+(r===2&&e===0&&q===1&&t===1),z=+(r===2&&e===1&&q===0&&t===1),v=+(r===2&&e===2&&q===0&&t===1),B=u+z+v,b33=u*+(ks==='33'),pure=+(r===3&&e===0&&q===0&&t===0);
 assert(!A||p===0,'A parity');assert(!(u||v)||['24','33'].includes(ks),'u');assert(!z||ks==='23','z');assert(!pure||n[1]<2,'two leaves');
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
 const cheap=r===3&&n[2]===2&&sum(n.slice(7))===1,other=cheap?0:cap3u,W=+(r===2&&t===0&&n[3]>0),N=+(r===2&&t===1&&n[3]>0&&!B),C1=+(cheap&&t===1),base=r===2&&t===0?n[3]:0;
 a(p,'lateral',4*b33-2*W);a(1-p,'lateral',-3*other);
 a(p,'lateral_all',4*b33-4*W-N);a(1-p,'lateral_all',2*C1-4*other);
 a(p,'cheap_t0',-2*base-N);a(1-p,'cheap_t0',2*C1);
 a(p,'zextra',z-(e&&r%2?n[3]:0));a(p,'zcomp2',z);a(1-p,'zcomp2',-+(r===2&&t===1&&n[2]&&K[r-1]===8));
 a(p,'zcomp3',z);a(1-p,'zcomp3',-(r===3&&t<=2&&!n[1]?Math.min(t,n[2]*n[8]):0));
 for(let mask=0;mask<16;mask++){let val=z;[1,3,5,7].forEach((k,j)=>{if(mask>>j&1)val-=p===1&&r===k&&e&&(k!==1||e===2)?n[3]:0;else val-=+(p===0&&r===3&&t>=1&&t<=2&&ks===[2,8,k].sort((a,b)=>a-b).join(''));});add('zmatch:'+mask,val);}
 for(const k of [2,3,4]){a(p,'c'+k,B*n[k]);let capacity=k===2?+(r===2&&t===1&&n[2]&&K[r-1]>=7):r===k&&t<=2*(k-2)?Math.min(t,n[2]*sum(n.slice(7))):0;a(1-p,'c'+k,-capacity);}
 for(let pp=0;pp<2;pp++)a(pp,'hi',4*B-t+(pp===p?2*(high?t:0)-2*B:0));
 const L=high?lo.filter((v,i)=>K[i]>=7):[];a(p,'hh',Math.max(0,...L,Math.ceil(sum(L)/2))-(high?t:0)+B);
 for(let k=2;k<=9;k++)if(r>=2&&n[k]){const nk=n[k],o=h-nk;const l=Math.max(0,t-c2(o),2*t-o*(h-1),nk*Math.max(0,r+k-10)),v=Math.min(2*t,nk*(h-1),nk*(k-1),t+c2(nk));a(p,'I:'+r+':'+k,l);a(1-p,'I:'+k+':'+r,-v);}
}
assert(rows.length===expected,'support');assert(C.double===caseCount*D,'exact double mark count');
for(let p=0;p<2;p++)assert(V[p].slice(0,4).join()===[(135+p)*D,375*D,16*p*D,(119+p)*D].join(),'moments');
assert(V[0][4]+V[1][4]===184*D&&V[0][5]===V[1][5],'square moments');
for(let r=1;r<=9;r++)for(let k=1;k<=9;k++)assert(edge[0][10*r+k]===edge[1][10*k+r],'degree handshake');
for(const [k,v] of Object.entries(C)){const bound=({A:2,leafmarks:4,double:caseCount,'0:closure':2,'1:zcomp3':2}[k]||0)*D;assert(Number.isSafeInteger(v)&&v<=bound,k+': '+v+' > '+bound);}
assert((V[0][5]+V[1][5])/4>=Btot,'U');
console.log({support:rows.length,denominator:D,moments:V,F:[V[0][5]+V[1][5],4*D],B:[Btot,D],pure:pures,cap:caps,cutRows:Object.keys(C).length,scaledMarkedLeaves:C.leafmarks});

}
check(0,46786596,46,`1 1 1 4 0 2 187146384
0 1 0 5 0 3 366965784
1 1 0 5 0 3 743627718
0 2 0 1 0 13 23124156
0 2 0 2 0 15 164022228
0 2 0 1 0 22 70449036
1 2 1 1 0 23 467562846
0 2 0 2 0 24 326664774
1 2 1 1 1 25 23584050
0 2 0 2 1 26 23584050
0 2 0 1 1 33 531381804
0 2 0 2 0 33 1039639452
1 2 0 1 1 33 304178808
1 2 0 2 0 33 152586795
1 2 1 1 1 34 47168100
0 3 0 0 1 137 743627718
1 3 0 0 1 137 366965784
1 3 0 0 0 225 17509359
0 3 0 0 1 227 655525716
1 3 0 0 1 227 1062763608
1 3 0 0 0 234 615591576
0 3 0 0 1 236 117210720
1 3 0 0 1 236 365905002
1 3 1 0 0 244 23124156
0 3 0 0 0 333 1528267517
1 3 0 0 0 333 1374277621
0 3 0 0 1 335 36411168
1 3 0 0 1 344 47168100
1 4 0 0 0 2246 80616342
0 4 0 0 1 2356 47168100
1 4 0 0 0 2444 165432090
0 4 0 0 0 3335 44031792
0 4 0 0 0 3344 288456306
1 5 0 0 2 22377 36411168
1 5 0 0 0 22445 45599946
0 5 0 0 1 22555 11792025
0 5 0 0 0 33335 869421
0 5 0 0 1 33355 4677225
1 5 0 0 9 77777 4551396
1 6 0 0 1 224444 11792025
0 6 0 0 0 333333 34112053
1 6 0 0 0 333333 19535120
0 6 0 0 1 333344 40308171
0 7 0 0 2 3333333 122321928
1 7 0 0 2 3333333 199879062
0 7 0 0 3 3333335 95579316`);
check(2,124281926,47,`1 1 1 4 0 2 497127704
0 1 0 5 0 3 1336354377
1 1 0 5 0 3 1336354377
0 2 0 2 0 15 497127704
0 2 0 1 0 22 248563852
1 2 1 1 0 23 573835534
0 2 0 2 0 24 325271682
1 2 2 1 0 24 248563852
1 2 1 1 1 25 28094830
0 2 0 2 1 26 28094830
0 2 0 1 1 33 1231645005
0 2 0 2 0 33 2463290010
1 2 0 1 1 33 1160524279
1 2 0 2 0 33 1860255916
1 2 1 1 1 34 392325044
1 2 0 2 1 35 59846524
0 3 0 0 1 137 1336354377
1 3 0 0 1 137 1336354377
0 3 0 0 0 225 127893176
1 3 0 0 0 225 601593486
0 3 0 0 1 227 2773220126
1 3 0 0 1 227 2463290010
0 3 0 0 0 234 1265340888
1 3 0 0 0 234 1243673388
1 3 0 0 1 236 16429650
0 3 0 0 0 333 3377228767
1 3 0 0 0 333 3378974717
0 4 0 0 1 2266 70237075
0 4 0 0 2 2277 125925447
1 4 0 0 0 2345 325271682
0 4 0 0 0 2444 248563852
0 4 0 0 0 3335 241341352
0 4 0 0 0 3344 259824666
1 4 0 0 0 3344 470034603
1 5 0 0 0 22355 47313096
1 5 0 0 2 22377 80580080
1 5 0 0 0 22445 120670676
0 5 0 0 1 24445 87941354
0 5 0 0 0 33335 127355514
0 5 0 0 0 33344 30723810
1 5 0 0 9 77777 10072510
1 6 0 0 2 244444 28094830
0 6 0 0 0 333333 2738275
0 7 0 0 2 3333333 361501161
1 7 0 0 2 3333333 497135324
0 7 0 0 3 3333335 211522710
1 7 0 0 3 3333344 125925447`);
