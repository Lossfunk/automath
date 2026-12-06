#include <cstdint>

using U=uint64_t;
using W=__uint128_t;
static constexpr U Q=U(1)<<48;
struct B {
 U l=0,h=0;
 B add(B o) const {return {l+o.l,h+o.h};}
 B ratio(U a,U b) const {return {U(W(l)*a/b),U(W(h)*a/b)+1};}
 B prod(B o) const {return {U(W(l)*o.l/Q),U(W(h)*o.h/Q)+1};}
 B prob() const {return {l,std::min(Q,h)};}
 B diff(B o) const {return {l>o.h?l-o.h:0,h-o.l};}
};
static B power_ratio(U a,U b,U m) {
 B p=B{Q,Q}.ratio(a,b).prob(), out{Q,Q};
 while(m){
  if(m&1)out=out.prod(p).prob();
  m>>=1;
  if(m)p=p.prod(p).prob();
 }
 return out;
}
struct Bound { B w,z; };
static Bound enclosing(const Group& s,I t) {
 U n=s.n,m=s.m;
 size_t q=std::upper_bound(s.v.begin(),s.v.end(),t>=0?t/2:(t-1)/2)-s.v.begin();
 U a=s.c[q],b=n-a;
 if(a==0)return {{0,0},{Q,Q}};
 if(b==0)return {{Q,Q},{Q,Q}};
 U mode=(n+1)*a/n;
 B Z,T,M,unit{Q,Q};
 auto put=[&](U k,B v){Z=Z.add(v);if(k>m)T=T.add(v);else if(k==m)M=v;};
 put(mode,unit);
 // Unnormalized weights relative to the mode; since ratios are <=1,
 // true weights never exceed Q in scaled units.
 for(U k=mode; k<n;){
  unit=unit.ratio((n-k)*a,(k+1)*b).prob();put(++k,unit);
 }
 unit={Q,Q};
 for(U k=mode; k>0;){
  unit=unit.ratio(k*b,(n-k+1)*a).prob();put(--k,unit);
 }
 // No omitted tails. Reuse the previous prefix power and the upper
 // power if the monotone upper endpoint hasn't moved.
 size_t j=s.v.size(),pj=j;
 B extra,prev,u{0,0};
 for(size_t i=0;i<q;++i){
  while(j>q && s.v[i]+s.v[j-1]>t)--j;
  if(j==q)break;
  B p=power_ratio(s.c[i+1],a,m);
  if(j!=pj){u=power_ratio(n-s.c[j],b,m);pj=j;}
  extra=extra.add(p.diff(prev).prod(B{Q,Q}.diff(u)));
  prev=p;
 }
 return {T.add(M.prod(extra.prob())),Z};
}
// All comparisons cross-multiply intervals; never divide by a rounded
// normalization. Return 0 if the interval overlaps the decision boundary.
static int decision(Bound c,U num,U den) {
 if(W(c.w.h)*den < W(c.z.l)*num)return -1;
 if(W(c.w.l)*den >= W(c.z.h)*num)return 1;
 return 0;
}
static void require(bool b){if(!b)std::abort();}
struct Bench {std::pair<I,I> ends;size_t levels;bool fallback;};
static Bench guarded_proposal(Group g,I a,I b){
 auto n=g.v.size();
 if(decision(enclosing(g,a-1),1,40)==-1 && decision(enclosing(g,a),1,40)==1
   && decision(enclosing(g,b-1),39,40)==-1 && decision(enclosing(g,b),39,40)==1)
   return {{a,b},n,false};
 return {State(std::move(g)).direct(),n,true};
}
static Bench run(const vector<I>& x,const std::string& mode){
 Group g(x); auto n=g.v.size();
 if(mode=="bounded"){
  auto [a,b]=g.proposal();
  return guarded_proposal(std::move(g),a,b);
 }
 State s(std::move(g));
 if(mode=="direct")return {s.direct(),n,false};
 if(mode=="gmp")return {s.certified(),n,false};
 if(mode=="support-certified")return {s.certified(true),n,false};
 return {s.pairs(),n,false};
}
