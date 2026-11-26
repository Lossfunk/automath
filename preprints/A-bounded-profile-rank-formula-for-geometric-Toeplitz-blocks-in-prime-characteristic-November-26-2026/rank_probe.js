// Exploratory proof testing for manageable integer inputs, not a certified implementation.

function mod(x,p){return ((x%p)+p)%p}
function inv(x,p){for(let i=1;i<p;i++)if(x*i%p===1)return i;throw Error("bad inv")}
function elim(A,n,p){A=A.map(a=>a.slice());let r=0;for(let j=0;j<n&&r<A.length;j++){let i=A.findIndex((a,i)=>i>=r&&a[j]!==0);if(i<0)continue;[A[r],A[i]]=[A[i],A[r]];let v=inv(A[r][j],p);A[r]=A[r].map(x=>x*v%p);for(let i=r+1;i<A.length;i++){let f=A[i][j];if(f)A[i]=A[i].map((x,k)=>mod(x-f*A[r][k],p))}r++}return [r,A]}
function pick(n,k,p){let r=1;while(n||k){const a=n%p,b=k%p;if(a<b)return 0;for(let j=1;j<=b;j++)r=r*(a+1-j)*inv(j,p)%p;n=Math.floor(n/p);k=Math.floor(k/p)}return r}
function oracle(C,R,c,d,ell,p,compressed){
 const D=d+1,M=d*ell,L=M+C,s=c+C-R,t=c+C;
 let P=1,e=D,P0=1;while(e%p===0){P*=p;e/=p}while(P0<ell)P0*=p;
 const cuts=[...new Set([0,D,s%D,t%D,L%D])].sort((a,b)=>a-b);
 let local=0,cons=[];
 for(let i=1;i<cuts.length;i++){
  let lo=cuts[i-1],hi=cuts[i],Q=[[0,s],[t,L]].map(([a,b])=>[Math.ceil((a-lo)/D),Math.ceil((b-lo)/D)]);
  const reps=new Map();
  function consider(b,a0,a1){if(a0>=a1)return;
   for(let a=a0;a<Math.min(a1,a0+P0);a++)reps.set(mod(b,P0)+","+mod(a,P0),[b,a])}
  if (!compressed) for(let x=lo;x<hi;x++)reps.set(x,[Math.floor(x/P),x%P]);
  else {const b0=Math.floor(lo/P),b1=Math.floor((hi-1)/P);
  if(b0===b1)consider(b0,lo%P,(hi-1)%P+1);
  else {consider(b0,lo%P,P);consider(b1,0,(hi-1)%P+1);
   for(let b=b0+1;b<Math.min(b1,b0+1+P0);b++)consider(b,0,P)}}
  let qcount=Q.reduce((s,[a,b])=>s+b-a,0);
  let ranks=new Map();
  for(const [b,a] of reps.values()){
   let high=new Set();
   for(const [qa,qb] of Q)for(let q=qa;q<Math.min(qb,qa+P0);q++)high.add(mod(b+e*q,P0));
   let cols=[...high],split=cols.length;
   const A=Array.from({length:ell},(_,j)=>{
    const left=cols.map(x=>pick(x,j,p));
    const right=Array.from({length:ell},(_,v)=>{
      const u=ell*P-ell+v, ch=u%P;if(Math.floor(u/P)!==j||ch<a)return 0;
      return mod((ch-a)%2?-pick(ch,a,p):pick(ch,a,p),p);
    });return left.concat(right);
   });
   const [r,red]=elim(A,split,p);ranks.set(mod(b,P0),r);
   for(let j=r;j<ell;j++)cons.push(red[j].slice(split));
  }
  const b0=Math.floor(lo/P),b1=Math.floor((hi-1)/P);
  if(b0===b1)local+=(hi-lo)*(qcount-ranks.get(mod(b0,P0)));
  else {local+=(P-lo%P)*(qcount-ranks.get(mod(b0,P0)))+((hi-1)%P+1)*(qcount-ranks.get(mod(b1,P0)));
   for(let b=b0+1;b<Math.min(b1,b0+1+P0);b++)local+=(1+Math.floor((b1-1-b)/P0))*P*(qcount-ranks.get(mod(b,P0)))}
 }
 return local+ell-elim(cons,ell,p)[0]
}
function mul(A,B,p){let C=Array(A.length+B.length-1).fill(0);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)C[i+j]=(C[i+j]+A[i]*B[j])%p;return C}

let count=0;
for(const p of [2,3,5,7])for(let m=1;m<=10;m++)for(let n=m;n<=13;n++)for(let d=1;d<=13;d++){
 let gamma=[1];
 for(let l=1;l<=5;l++){
  gamma=mul(gamma,Array(d+1).fill(1),p);
  for(let k=l*d+1;k<=m+n-1;k++){
   const u=i=>Math.min(i,m,m+n-i);
   const R=u(k-l*d),C=u(k),c=Math.max(0,Math.min(k-n,l*d));
   const original=Array.from({length:R},(_,i)=>Array.from({length:C},(_,j)=>gamma[j-i+c]||0));
   const expected=C-elim(original,C,p)[0];
   const plain=oracle(C,R,c,d,l,p,false),compressed=oracle(C,R,c,d,l,p,true);
   if(expected!==plain||expected!==compressed)throw Error(JSON.stringify({p,m,n,d,l,k,expected,plain,compressed}));
   count++;
  }
 }
}
console.log({count});

const m=10**9,n=m,D=3*2**20,ell=3,d=D-1,k=m+Math.ceil(ell*d/2);
const u=i=>Math.min(i,m,m+n-i),R=u(k-ell*d),C=u(k),c=Math.max(0,Math.min(k-n,ell*d));
const nullity=oracle(C,R,c,d,ell,2,true);
console.log({m,n,D,ell,k,R,C,c,nullity,rank:C-nullity});

